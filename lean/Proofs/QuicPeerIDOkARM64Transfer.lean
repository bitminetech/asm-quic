import Proofs.QuicPeerIDOkARM64Grant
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

structure Answered (base : Address) (s t : State) : Prop where
  pc : t.pc = base+360
  live : t.status = .Running
  sp : t.sp = buf s
  stable : Stable s t.mem
  value : t.mem.read64 (loc s 336) = computed s

def comparison (base : Address) (t : State) :=
  Quic.BytesIs.ARM64.publicTrace (comparePC base) (equalPC base) t

theorem comparison_eq {s' t' : State} (pub : Public s s') (h : Args base s t) (h' : Args base s' t') :
    comparison base t = comparison base t' := by
  obtain ⟨stack,ptr,len,ext,_⟩ := pub
  simp only [comparison,Quic.BytesIs.ARM64.publicTrace,Quic.BytesIs.ARM64.prefixTrace,
    Quic.BytesIs.ARM64.returnTrace,h.sizes.1,h.sizes.2,h'.sizes.1,h'.sizes.2,
    h.count,h.left,h.right,h.extent,h.out,h'.count,h'.left,h'.right,h'.extent,h'.out,
    idPtr,loc,buf,expected,idCount,len,stack,ptr,ext]

theorem transfer (e : Entry base delta s) (h : Args base s t) :
    ∃ u, Quic.BytesIs.ARM64.Invocation (comparePC base) (equalPC base) (comparison base t) t u ∧
      (comparison base t).length ≤ 328 ∧ Answered base s u := by
  obtain ⟨u,run,pc,live,_,mem,frame,bound,_⟩ :=
    Quic.BytesIs.ARM64.directTransfer _ _ _ t (h.checked e)
  have hn := idBound s
  have he := e.idBound
  have n : (Quic.BytesIs.ARM64.count t).toNat = idCount s := by
    rw [h.sizes.1,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have k : (Quic.BytesIs.ARM64.extent t).toNat = extent s := by
    rw [h.sizes.2,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  rw [n] at bound
  rw [Quic.BytesIs.ARM64.visibleMemory,n,k,h.left,h.right,h.out,
    h.values.key.resultEq e h.values.stable] at mem
  refine ⟨u,run,by unfold comparison;omega,pc,live,?_,?_,?_⟩
  · have same := congrArg State.sp frame.2
    exact Eq.trans (show u.sp = t.sp from same) h.sp
  · rw [mem];exact h.values.stable.word e (by unfold Writable;decide) _
  · rw [mem,word_roundtrip]

end Quic.PeerIDOk.ARM64
