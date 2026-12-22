import Expected.QuicPeerIDOkX86Outcome
import Proofs.QuicPeerIDOkX86Restore
namespace Quic.PeerIDOk.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.PeerIDOk.Registered

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {win : Bool} {base : Val} {s t u : Cpu} {a : Val}


variable {i j k n : Nat} {m l : Mem} {q : Bool} {v p x : Val}

def finishLog (base : Val) (s : Cpu) : List Event :=
  ⟨base+362,8,[(.read,loc s 272,8)]⟩ :: popLog base s.regs.rsp

theorem finish (e : Entry win base s) (h : Answered base s t) :
    ∃ out, Path base t (finishLog base s) out ∧ Returned s out := by
  have p := single362 (s:=t) (h.stable.code e) h.pc h.live
  rw [h.sp] at p
  have back : Back base s (op362 t) := by
    refine ⟨?_,h.live,h.sp,h.stable⟩
    change t.rip+8 = _
    rw [h.pc,BitVec.add_assoc];rfl
  obtain ⟨v,run,mem,sp,pc,live,regs,val,df⟩ := restorePath e back
  refine ⟨v,p.trans run,pc,sp,live,regs,df.trans h.df,val.trans ?_,?_⟩
  · change t.mem.readSize .q (t.regs.rsp+272) = _
    rw [h.sp];exact h.value
  · intro p hp
    rw [mem]
    have := e.stackLower
    refine (h.stable p ?_).trans (prologueAway e 6 (by decide) ?_)
    all_goals unfold scratchFree outside at * <;> omega

def startLog (base : Val) (s : Cpu) (q : Bool) :=
  prefixLog base s ++ (stageLog base s q ++ (alignLog base q ++ callLog base s q))

theorem startRun (e : Entry win base s) (mode : q = decide (size s ≤ 42)) :
    ∃ a b, Path base s (startLog base s q) a ∧ (startLog base s q).length ≤ 32 ∧
      Quic.Copy.X86_64.Executes (copyPC base) (copyLog base s q) a b ∧
      (copyLog base s q).length ≤ 132 ∧ Copied base s b q := by
  obtain ⟨t,r,h⟩ := choose e
  obtain ⟨u,g,k⟩ := stage e h mode
  obtain ⟨v,l,j⟩ := alignPath e k
  obtain ⟨a,p,w⟩ := callPath e j
  obtain ⟨b,c,d⟩ := copied e w
  refine ⟨a,b,r.trans (g.trans (l.trans p)),?_,c,?_,d⟩
  · cases q <;> simp [startLog,prefixLog,stageLog,callLog,saveLog,alignLog]
  · have := e.hostBound
    simp [copyLog,Quic.Copy.X86_64.expectedTrace,Quic.Copy.X86_64.transfers] <;> omega

end Quic.PeerIDOk.X86_64
