module
public import P.Transfer

@[expose] public section
noncomputable section
namespace Expo.Poisson.Stage
open Real Data Function Finset Equiv
open scoped Classical
variable {G : Stage} {E : Data} {j : ℕ} {F : Type} [Field F] [Fintype F]

structure Terminal (G : Stage) (E : Data) : Prop where
  ok : G.Ok
  grade : Rescale G.D E G.p
  small : G.ε ≤ 1
  gp : 0 < G.γ
  thin : G.W ≤ G.D.C*volume G.D
  budget : G.cost E ≤ G.η

theorem Terminal.exit (t : Terminal G E) (odd : (2:F) ≠ 0)
    (g : Arc F E.c)
    (gap : (j:ℝ)+1/G.γ+volume G.D/G.D.C+2 ≤ G.a*volume G.D*exp (-G.ε)) : G.Exit F j := by
  intro n m k w d h z small e low fee
  obtain ⟨i,v,b,y,u,a⟩ := trim h (cutoff G.D) m
  obtain ⟨mi,s⟩ := z.space t.ok small t.small t.gp fee low e u gap
  have q := t.grade
  have o := induction_bound q.ready odd g m (q.fits z.sum u)
    (scaled_admit y E q.ready t.ok.hp q.temp m) (by omega : m+(i-m)=i)
  exact a.trans ((o.1 mi).trans ((z.cost t.ok q t.thin u mi s).trans
    (add_le_add_left t.budget _)))

theorem Terminal.apply (t : Terminal G E) (odd : (2:F) ≠ 0) (g : Arc F E.c)
    (gap : (j:ℝ)+1/G.γ+volume G.D/G.D.C+2 ≤ G.a*volume G.D*exp (-G.ε))
    (m : ℕ) : G.Claim F j m := late t.ok odd (t.exit odd g gap) m
