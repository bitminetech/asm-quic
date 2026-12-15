import Expected.QuicSetLossTimerRFCBaseline
import Proofs.QuicSetLossTimerRFCArtifact

namespace Quic.SetLossTimer.RFC9002.Registered

theorem verify {p} (m : Target p) (total : Total m)
    (same : ∀ a b, m.samePublic a b → m.inputs a = m.inputs b)
    (publicPlan : PublicSchedule m) : Quic.Baseline.Equal (requirements m) := by
  have allRuns : EveryReturn m := by
    intro c admitted t returned
    obtain ⟨u,trace,w⟩ := total c admitted
    exact ⟨trace, First.unique w.returns returned ▸ w⟩
  have success : Success m := by
    intro c admitted t returned
    obtain ⟨_,w⟩ := allRuns c admitted t returned
    exact w.status
  have independent : Independent m := by
    intro a b ha hb h s t rs rt
    obtain ⟨_,u⟩ := allRuns a ha s rs
    obtain ⟨_,v⟩ := allRuns b hb t rt
    refine ⟨(success a ha s rs).trans (success b hb t rt).symm, _,u.output,?_⟩
    rw [same a b h]
    exact v.output
  have cost : Cost m := by
    intro a b ha hb h x y hx hy base charge
    rw [publicPlan a b ha hb h x y hx hy]
  have localRun : LocalOnly m := by
    intro c admitted t returned
    obtain ⟨tr,w⟩ := allRuns c admitted t returned
    exact ⟨tr,w.retired,w.access,w.abi,w.output⟩
  exact ⟨allRuns,success,⟨total,allRuns⟩,independent,success,⟨success,localRun⟩,
    localRun,localRun,localRun,localRun,localRun,localRun,localRun,⟨Artifact.placements,total⟩,
    allRuns,localRun,localRun,total,total,publicPlan,publicPlan,publicPlan,cost,
    ⟨independent,publicPlan⟩,cost,localRun,⟨localRun,success⟩,localRun,localRun⟩

end Quic.SetLossTimer.RFC9002.Registered
