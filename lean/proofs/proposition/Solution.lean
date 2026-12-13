-- trureturing-ref: bac0f83c1d26bb10de1995d81adf74aaaf48b433
import Target
import D5.S3.Combinatorics.Graph.CopsAndRobbers.KowalReversiblePatrol

open KowalReversiblePatrol in
theorem wishpool_disproof : ¬ wishpool_target_prop := by
  have history_eq {V : Type} (σ : KowalObservedStrategy V) (c : ℕ → V)
      (initial : List V × List V) (t : ℕ) :
      kowalHistory σ c initial t = history σ c initial t := by
    induction t with
    | zero => rw [kowalHistory, history]
    | succ t ih => rw [kowalHistory, history, ih]; rfl
  have capture_eq {V : Type} (G : SimpleGraph V) (radius : ℕ)
      (σ : KowalObservedStrategy V) (c : ℕ → V) (r : V) (n : ℕ) :
      KowalCapturesWithin G radius σ c r n = CapturesWithin G radius σ c r n := by
    simp only [KowalCapturesWithin, CapturesWithin, kowalRobberAt, robberAt, history_eq]
  have sure_eq {V : Type} (G : SimpleGraph V) (radius : ℕ) :
      KowalSureAt G radius = SureAt G radius := by
    simp only [KowalSureAt, SureAt, capture_eq]
    rfl
  have almost_sure_eq {V : Type} (G : SimpleGraph V) (radius : ℕ) :
      KowalAlmostSureAt G radius = AlmostSureAt G radius := by
    simp only [KowalAlmostSureAt, AlmostSureAt, capture_eq]
    rfl
  intro h
  apply result
  rw [claim.eq_def]
  intro V _ _ G _ size ecc sure almostSure htree htriod hhalf hsure halmost
  exact h V G size ecc sure almostSure htree htriod hhalf
    (by simpa only [sure_eq] using hsure)
    (by simpa only [almost_sure_eq] using halmost)
