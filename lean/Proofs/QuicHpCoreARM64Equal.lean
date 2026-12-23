import Expected.QuicHpCoreARM64Outcome
import Proofs.QuicHpCoreARM64Commit

namespace Quic.HpCore.ARM64
open Arm64 Quic.Baseline
open Crypto.Baseline (BorrowScope)
open Crypto.AES128CTR.ARM64
open Crypto.ARM64.Imported (InstructionObservation read8_of_cell)
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

variable {os : OS} {base : Address} {s t u : State} {scope : BorrowScope}

def transcript (base : Address) (s : State) (aes : List InstructionObservation) : Trace :=
  ⟨launchLog base s,aes,finishLog base s ++ restoreLog base (stack s)⟩

theorem sameTrace (base : Address) (same : Public s t) {xs ys} (inner : xs = ys) :
    transcript base s xs = transcript base t ys := by
  simp only [transcript,launchLog,finishLog,staging,stack,inner,same.1,same.2.2.1,same.2.2.2.1]

theorem budget : wrapperSuccessBudget 16 ≤ aesLimit := by decide +kernel

theorem complete (e : Entry os base s) (pre : Path (win os) base s (launchLog base s) t)
    (run : ScopedReturn (childPC os base) scope t u (wrapperSuccessEvents t))
    (len : (wrapperSuccessEvents t).length ≤ wrapperSuccessBudget 16) (back : Resumed base s u) :
    Run os base s (transcript base s (wrapperSuccessEvents t)) := by
  obtain ⟨v,store,h,rv,bytes⟩ := commit e back
  obtain ⟨out,restore,mem,sp,pc,live,status,nv⟩ := restorePath e h
  refine ⟨out,⟨t,u,pre,rfl,run.run,Nat.le_trans len budget,store.trans restore,rfl⟩,
    live,pc,sp,nv,status.trans rv,?_⟩
  rw [mem]
  exact ⟨bytes,fun _ sep off => read8_of_cell _ (h.stable.clearRead e ⟨e.off.mpr sep,off⟩)⟩

theorem equal (os : OS) (base : Address) : EqualAt os base := by
  intro s t l r es et pub
  obtain ⟨e,g⟩ := es
  obtain ⟨f,k⟩ := et
  obtain ⟨a,pa,h⟩ := launch e
  obtain ⟨b,pb,j⟩ := launch f
  obtain ⟨u,runA,lenA,postA⟩ := h.invoke e g
  obtain ⟨v,runB,lenB,postB⟩ := j.invoke f k
  have same := (h.ready e g).public (j.ready f k) (h.public j pub)
  have left := complete e pa runA lenA postA
  rw [sameTrace base pub same] at left
  exact ⟨_,left,complete f pb runB lenB postB⟩

#print axioms equal

end Quic.HpCore.ARM64
