import Expected.QuicHpCoreX86Outcome
import Proofs.QuicHpCoreX86Commit

namespace Quic.HpCore.X86_64
open X86 Quic.TlsHash.X86_64
open Crypto.Baseline (Authority)
open Crypto.AES128CTR.X86_64
open Quic.HpMask (zeroInput)
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

variable {os : OS} {base : Val} {s t u : Cpu} {a : Authority}

def transcript (base : Val) (s : Cpu) (aes : List Crypto.X86_64.Event) : Trace :=
  ⟨launchLog base s,aes,finishLog base s ++ popLog base s.regs.rsp⟩

theorem sameTrace (base : Val) (same : Public s t) {xs ys} (inner : xs = ys) :
    transcript base s xs = transcript base t ys := by
  simp only [transcript,launchLog,finishLog,staging,inner,same.1,same.2.2.1,same.2.2.2.1]

theorem budget {c : WrapperInvocation base} (z : c.input = zeroInput) : c.bound ≤ aesLimit := by
  rw [WrapperInvocation.bound,z]
  decide +kernel

theorem complete (e : Entry os base s) (pre : Path base s (launchLog base s) t)
    {c : WrapperInvocation (childPC os base)} (z : c.input = zeroInput)
    (run : CtrNativeRun (childPC os base) a t (wrapperEvents c) u)
    (len : (wrapperEvents c).length ≤ c.bound) (back : Returned base s u) :
    Run os base s a (transcript base s (wrapperEvents c)) := by
  obtain ⟨v,store,h,rv,df,bytes⟩ := commit e back
  obtain ⟨out,restore,mem,sp,pc,live,nv,status,direction⟩ := restorePath e h
  refine ⟨out,⟨t,u,pre,rfl,run,Nat.le_trans len (budget z),store.trans restore,rfl⟩,
    live,pc,sp,nv,direction.trans df,status.trans rv,?_⟩
  rw [mem]
  refine ⟨bytes,?_⟩
  intro x sep off
  have free := e.off.mpr sep
  exact (h.stable x (.inl ⟨free,off⟩)).trans ((initial e).same _ free)

theorem equal (os : OS) (base : Val) : EqualAt os base := by
  intro s t l r es et pub
  obtain ⟨e,g⟩ := es
  obtain ⟨f,k⟩ := et
  obtain ⟨a,pa,h⟩ := launch e g.address
  obtain ⟨b,pb,j⟩ := launch f k.address
  obtain ⟨ca,u,ea,za,runA,lenA,postA⟩ := h.invoke e g
  obtain ⟨cb,v,eb,zb,runB,lenB,postB⟩ := j.invoke f k
  have same := wrapper_trace_public ca cb (by rw [ea,eb];exact h.public j pub)
  have left := complete e pa za runA lenA postA
  rw [sameTrace base pub same] at left
  exact ⟨_,left,complete f pb zb runB lenB postB⟩

#print axioms equal

end Quic.HpCore.X86_64
