import WeightedCut
import HighSums
import PhysicalBounds
open Matrix Finset Residual HighAudit CB5D
open MomentAudit (negTwice)
open scoped ComplexOrder
noncomputable section
namespace C862

variable {n ι κ : Type} [Fintype n] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {P Q : Matrix n (κ ⊕ ι) ℂ}

theorem frame_cut (hp : Pᴴ*P=1) (hq : Qᴴ*Q=1) (D : M κ) (E : M ι)
    (i : ι) (r s : ℂ) (hi : E i i = 0) (he : trace E = 0)
    {L F : M n} (hl : L = frame P Q (split D (model i r s)))
    (hf : F = frame P Q (split (0 : M κ) E)) (htr : trace (L*F) = 0)
    (top : ∀ x : n → ℂ, ∑ j, ‖((L+F)ᴴ *ᵥ x) j‖^2 ≤ hs D*(∑ j, ‖x j‖^2))
    {h m T Z U X : ℝ} (hdim : h=8 ∨ 10 ≤ h) (hh : h = 2*m+4)
    (hb : (m+2)*hs L = (m+2)*T + m*X)
    (ht0 : 0 ≤ T) (hx : 0 ≤ X) (hu0 : 0 ≤ U) (htu : Z+U ≤ T)
    (hu : U^2+2*T*U=T^2-Z^2)
    (ht : ‖trace (L*L)‖ ≤ Z+hs L-T)
    (hmom : moments h L-(2*T+U)^2 ≤ 2*m*(T+X)^2-m*(X-Z)^2+2*T^2+2*Z^2+U^2)
    {l : ℝ} (hcomp : 2*T+U ≤ l) :
    Cut (h-2) (h*hs (L+F)) (moments h (L+F)) l := by
  have hm : 1 ≤ m := by rcases hdim with l|l <;> linarith
  let R := model i r s+E
  have add : L+F = frame P Q (split D R) := by
    rw [hl,hf]
    simp only [frame,← Matrix.add_mul,← Matrix.mul_add,split,fromBlocks_add,add_zero,R]
  have mass : hs (L+F) = hs D + hs R := by rw [add,frame_mass hp hq]
  have sep : energy (L+F) ≤ (hs D)^2 + (hs (L+F) - hs D)^2 := by
    rw [mass,add_sub_cancel_left,add,frame_energy hp hq,split_energy]
    exact add_le_add (energy_cap D) (energy_cap R)
  unfold Cut
  rw [show h-2-1=h-3 by ring]
  apply combined (L+F) hdim (energy_top _ top) sep
  intro range
  exact witness_bound hp hq D E i r s hi he hl hf htr hm hh hb ht0 hx hu0 htu hu ht hmom
    range hcomp

variable {d m : ℕ} {U V : Axes d m}

theorem aligned_cut
    (hd : 4 ≤ d) (hm : d=2+m) (L : Square (Fin d)) (ht : trace L=0)
    (u : Uᴴ*U=1) (ur : U*Uᴴ=1) (v : Vᴴ*V=1) (vr : V*Vᴴ=1)
    (c : ∀ i j, U i (.inr j)=V i (.inr j)) (p : ℝ) (hp : 0 < p)
    (rc : RowCol (Uᴴ*L*V) p)
    (top : ∀ x : Fin d → ℂ, ∑ j, ‖(Lᴴ *ᵥ x) j‖^2 ≤ p*(∑ j, ‖x j‖^2))
    (l : ℝ) (b : CB5D.PhysicalBounds d m L V l) :
    Cut (2*d-2) (2*d*hs L) (moments (2*d) L) l := by
  let A := Vᴴ*L*V
  let R := Uᴴ*L*V
  obtain ⟨s,T,Z,W,X,bt,htr,hb,ht0,hx,hu0,htu,hu,t,hmo,low⟩ := b
  let L₀ := V * base A s * Vᴴ
  let F := L-L₀
  have eq : L₀+F=L := by unfold F; abel
  have m₀ : Uᴴ*L₀*V=base R s := (mixed u v vr c L s).1
  have m₁ : Uᴴ*F*V=R-base R s := by
    unfold F
    rw [Matrix.mul_sub,Matrix.sub_mul,m₀]
  have he : trace (resid R s)=0 := by
    rw [tail_trace,show R.toBlocks₂₂=A.toBlocks₂₂ from (mixed u v vr c L s).2]
    exact comp_trace vr L ht s bt
  have hl : L₀ = frame (columns U) (columns V)
      (split (single p) (model (pivot m) (R (.inl 1) (.inl 1)) s)) := by
    rw [← perm_base R s p rc,unperm,← m₀,recover ur vr]
  have hf : F = frame (columns U) (columns V) (split (0 : Square Unit) (resid R s)) := by
    rw [← perm_resid R s p rc,unperm,← m₁,recover ur vr]
  have high : 2*(d:ℝ)=8 ∨ 10 ≤ 2*(d:ℝ) := by
    rcases hd.eq_or_lt with e|e
    · left; rw [← e];norm_num
    · right;exact_mod_cast (show 10 ≤ 2*d by omega)
  have dim : 2*(d:ℝ)=2*(m:ℝ)+4 := by rw [hm]; push_cast; ring
  have claim := frame_cut (columns_iso U u) (columns_iso V v) (single p) (resid R s)
    (pivot m) (R (.inl 1) (.inl 1)) s (tail_diag R s) he hl hf htr
    (by rw [eq,single_hs p hp.le];exact top) high dim hb ht0 hx hu0 htu hu t hmo low
  rwa [eq] at claim

theorem high_cut (hd : 4 ≤ d) (L : SmallMatrix d) (ht : trace L=0) (hn : L≠0)
    (l : ℝ) (h : ((l:ℂ) • (1 : Channel d) - negTwice L).PosSemidef) :
    Cut (2*d-2) (2*d*hs L) (moments (2*d) L) l := by
  have hm : d=2+(d-2) := by omega
  obtain ⟨p,hp,U,V,u,ur,v,vr,common,sv,top⟩ := exists_aligned_singular_frame hm L hn
  have b := all_physical_bounds hd hm L ht hn V v vr l h
  exact aligned_cut hd hm L ht u ur v vr common p hp (rows _ p sv) top l b

end C862
#print axioms C862.high_cut
