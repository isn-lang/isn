import IsnProofs.ParentCounterexample

/-!
# A top-level instance of the initial-parent counterexample

This is the shallow embedding of the finite-input example in
`tests/parent_swap.rs`. The call from `outer` passes its point clip to `s`;
the coordinate read of `h` resets the parent to the whole line. Only the
one-argument calls used in the example are identified with source calls.
-/

namespace Isn.ReachableParentCounterexample

open QBar ParentCounterexample

def sValue (args : List Res) : Expr :=
  .op addOne [.read "h" (.lit (Res.add (args.headD .err) (.q 1)))]

def sFirst (args : List Res) : Scope × Expr := (Scope.line, sValue args)
def sSecond : Scope × Expr := (later, .lit (.q 7))
def hEntries : Body Expr :=
  [(Scope.line, .call "s" [.lit (.q 1)]),
   (⟨ofRat 2, ofRat 2⟩, .lit (.q 7))]
def outerEntries : Body Expr :=
  [(parent, .call "s" [.lit (.q 0)])]

def program (swapped : Bool) : Prog := fun name args =>
  if name = "s" then
    if swapped then [sSecond, sFirst args] else [sFirst args, sSecond]
  else if name = "h" then hEntries
  else if name = "outer" then outerEntries
  else []

def top : Query := Query.top "outer" [] (ofRat 0)

theorem initial_disjoint (args : List Res) :
    ((program false) "s" args).Pairwise
      (fun e f => ∀ c ∈ parent, ¬ (c ∈ e.1 ∧ c ∈ f.1)) := by
  change ([sFirst args, sSecond] : Body Expr).Pairwise _
  simp only [List.pairwise_cons, List.mem_singleton, forall_eq]
  constructor
  · intro c hc h
    have h0 := hc.2
    have h1 := h.2.1
    exact (by norm_num : ¬ (1 : ℚ) ≤ 0) (ofRat_le_ofRat.mp (h1.trans h0))
  · simp

theorem overlap_outside_initial (args : List Res) :
    ofRat 1 ∉ parent ∧ ofRat 1 ∈ (sFirst args).1 ∧ ofRat 1 ∈ sSecond.1 := by
  norm_num [parent, sFirst, sSecond, later, Scope.line, Scope.mem_def]

theorem original : Reads (program false) top (.q 8) := by
  have hs : Reads (program false) ⟨"s", [.q 1], ofRat 1, Scope.line, none⟩ (.q 7) :=
    Reads.win (w := 2) (S := later) (v := .lit (.q 7)) (fun _ => .err)
      (by rw [winner_eq_winnerL]; rfl) (by simp [Query.body, program, sSecond])
      (by simp [reqsE]) (by simp [evalE])
  have hh : Reads (program false) ⟨"h", [], ofRat 1, Scope.line, none⟩ (.q 7) := by
    refine Reads.win (w := 1) (S := Scope.line) (v := .call "s" [.lit (.q 1)])
      (fun _ => .q 7) (by rw [winner_eq_winnerL]; rfl)
      (by simp [Query.body, program, hEntries]) ?_ ?_
    · intro rq hrq
      simp [reqsE, reqsL, evalE, evalL, Query.frame] at hrq
      subst rq
      simpa [Frame.query, Query.frame, Scope.inter, Scope.line] using hs
    · simp [evalE, evalL]
  have hs0 : Reads (program false) ⟨"s", [.q 0], ofRat 0, parent, none⟩ (.q 8) := by
    refine Reads.win (w := 1) (S := Scope.line) (v := sValue [.q 0])
      (fun _ => .q 7) (by rw [winner_eq_winnerL]; rfl)
      (by simp [Query.body, program, sFirst]) ?_ ?_
    · intro rq hrq
      simp [sValue, reqsE, reqsL, evalE, Query.frame] at hrq
      subst rq
      simpa [Frame.query, Query.frame] using hh
    · norm_num [sValue, evalE, evalL, addOne]
  refine Reads.win (w := 1) (S := parent) (v := .call "s" [.lit (.q 0)])
    (fun _ => .q 8) (by rw [winner_eq_winnerL]; rfl)
    (by simp [Query.body, top, Query.top, program, outerEntries]) ?_ ?_
  · intro rq hrq
    simp [reqsE, reqsL, evalE, evalL, Query.frame, top, Query.top] at hrq
    subst rq
    simpa [Frame.query, Query.frame, top, Query.top, Scope.inter, Scope.line, parent] using hs0
  · simp [evalE, evalL]

theorem reordered : Reads (program true) top (.q 9) := by
  have hh2 : Reads (program true) ⟨"h", [], ofRat 2, Scope.line, none⟩ (.q 7) :=
    Reads.win (w := 2) (S := ⟨ofRat 2, ofRat 2⟩) (v := .lit (.q 7)) (fun _ => .err)
      (by rw [winner_eq_winnerL]; rfl) (by simp [Query.body, program, hEntries])
      (by simp [reqsE]) (by simp [evalE])
  have hs1 : Reads (program true) ⟨"s", [.q 1], ofRat 1, Scope.line, none⟩ (.q 8) := by
    refine Reads.win (w := 2) (S := Scope.line) (v := sValue [.q 1])
      (fun _ => .q 7) (by rw [winner_eq_winnerL]; rfl)
      (by simp [Query.body, program, sFirst]) ?_ ?_
    · intro rq hrq
      simp [sValue, reqsE, reqsL, evalE, Query.frame] at hrq
      subst rq
      convert hh2 using 1; norm_num [Frame.query, Query.frame]
    · norm_num [sValue, evalE, evalL, addOne]
  have hh1 : Reads (program true) ⟨"h", [], ofRat 1, Scope.line, none⟩ (.q 8) := by
    refine Reads.win (w := 1) (S := Scope.line) (v := .call "s" [.lit (.q 1)])
      (fun _ => .q 8) (by rw [winner_eq_winnerL]; rfl)
      (by simp [Query.body, program, hEntries]) ?_ ?_
    · intro rq hrq
      simp [reqsE, reqsL, evalE, evalL, Query.frame] at hrq
      subst rq
      simpa [Frame.query, Query.frame, Scope.inter, Scope.line] using hs1
    · simp [evalE, evalL]
  have hs0 : Reads (program true) ⟨"s", [.q 0], ofRat 0, parent, none⟩ (.q 9) := by
    refine Reads.win (w := 2) (S := Scope.line) (v := sValue [.q 0])
      (fun _ => .q 8) (by rw [winner_eq_winnerL]; rfl)
      (by simp [Query.body, program, sFirst]) ?_ ?_
    · intro rq hrq
      simp [sValue, reqsE, reqsL, evalE, Query.frame] at hrq
      subst rq
      simpa [Frame.query, Query.frame] using hh1
    · norm_num [sValue, evalE, evalL, addOne]
  refine Reads.win (w := 1) (S := parent) (v := .call "s" [.lit (.q 0)])
    (fun _ => .q 9) (by rw [winner_eq_winnerL]; rfl)
    (by simp [Query.body, top, Query.top, program, outerEntries]) ?_ ?_
  · intro rq hrq
    simp [reqsE, reqsL, evalE, evalL, Query.frame, top, Query.top] at hrq
    subst rq
    simpa [Frame.query, Query.frame, top, Query.top, Scope.inter, Scope.line, parent] using hs0
  · simp [evalE, evalL]

theorem top_counterexample :
    (∀ args, ((program true) "s" args).Perm ((program false) "s" args)) ∧
    (∀ name, name ≠ "s" → program true name = program false name) ∧
    (∀ args, ((program false) "s" args).Pairwise
      (fun e f => ∀ c ∈ parent, ¬ (c ∈ e.1 ∧ c ∈ f.1))) ∧
    Reads (program false) top (.q 8) ∧ Reads (program true) top (.q 9) ∧
    ¬ Reads (program true) top (.q 8) := by
  refine ⟨?_, ?_, initial_disjoint, original, reordered, ?_⟩
  · intro args
    exact List.Perm.swap (sFirst args) sSecond []
  · intro name h
    funext args
    simp [program, h]
  · intro h
    have heq := Read.det reordered h
    have : (9 : ℚ) = 8 := QBar.ofRat_inj.mp (Res.num.inj heq)
    norm_num at this

end Isn.ReachableParentCounterexample
