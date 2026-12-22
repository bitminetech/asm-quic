import Expected.QuicPeerIDOkARM64Outcome
import Proofs.QuicPeerIDOkARM64Restore
namespace Quic.PeerIDOk.ARM64
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
variable {base delta a p : Address} {s t u : State}


open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)
open Quic.MessageHash.ARM64 (writable)
variable {i j k n : Nat} {m l : Memory} {q : Bool} {v : State} {x : Address}

def finishLog (base : Address) (s : State) : List Event :=
  ⟨base+360,4,[(.read,loc s 336,8)]⟩ :: ⟨base+364,4,[]⟩ :: restoreLog base (stack s)

theorem finish (e : Entry base delta s) (h : Answered base s t) :
    ∃ out, Path base delta t (finishLog base s) out ∧ Returned s out := by
  have p := one (s:=t) (k:=90) (h.stable.code e) (by decide) h.pc h.live (dec90 e)
    (op90_eq _ _ (bufAlign e h.sp) (by rw [h.sp];exact h.stable.read e (i:=336) (by decide)))
  have pc : (op90 t).pc = base+364 := by
    change t.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have q := one (s:=op90 t) (k:=91) (h.stable.code e) (by decide) pc h.live (dec91 e) (op91_eq _ _)
  have back : Written base s (op91 (op90 t)) := by
    refine ⟨?_,h.live,?_,h.stable⟩
    · change (op90 t).pc+4 = _
      rw [pc,BitVec.add_assoc];rfl
    · change t.sp+208 = stack s
      rw [h.sp,stack,buf];bv_omega
  obtain ⟨v,run,mem,sp,ret,live,val,regs⟩ := restorePath e back
  simp only [observe,h.sp] at p q
  refine ⟨v,p.trans (q.trans run),ret,live,sp,regs,val.trans ?_,?_⟩
  · change t.mem.read64 (t.sp+336) = _
    rw [h.sp];exact h.value
  · intro p hp
    rw [mem];exact h.stable.clearRead e hp

def callLog (base : Address) (s : State) (q : Bool) := if q then logShort base s else logLong base s

theorem callPath (e : Entry base delta s) (h : Ready base s t q) :
    ∃ u, Path base delta t (callLog base s q) u ∧ CopyStart base s u q := by
  cases q
  · exact callLong e h
  · exact callShort e h

def startLog (base : Address) (s : State) (q : Bool) :=
  pre base s ++ (stageLog base s q ++ callLog base s q)

theorem startRun (e : Entry base delta s) (mode : q = decide (size s ≤ 42)) :
    ∃ a b, Path base delta s (startLog base s q) a ∧ (startLog base s q).length ≤ 32 ∧
      Quic.Copy.ARM64.Executes (copyPC base) (copyLog base s q) a b ∧
      (copyLog base s q).length ≤ 646 ∧ Copied base s b q := by
  obtain ⟨t,r,h⟩ := choose e
  obtain ⟨u,g,k⟩ := stage e h mode
  obtain ⟨a,p,w⟩ := callPath e k
  obtain ⟨b,c,bound,d⟩ := copied e w
  refine ⟨a,b,r.trans (g.trans p),?_,c,bound,d⟩
  · cases q <;> simp [startLog,prefixLog,stageLog,callLog,pre,logShort,logLong]

end Quic.PeerIDOk.ARM64
