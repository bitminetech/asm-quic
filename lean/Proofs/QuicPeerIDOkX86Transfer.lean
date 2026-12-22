import Proofs.QuicPeerIDOkX86Grant
namespace Quic.PeerIDOk.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.PeerIDOk.Registered

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {win : Bool} {base : Val} {s t u : Cpu} {a : Val}


variable {i j k n : Nat} {m l : Mem} {q : Bool} {v p x : Val}

structure Answered (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = base+362
  live : t.ms = none
  df : t.flags.df = false
  sp : t.regs.rsp = s.regs.rsp-344
  stable : Stable s t.mem
  value : t.mem.readSize .q (loc s 272) = computed s

def comparison (base : Val) (t : Cpu) :=
  Quic.BytesIs.X86_64.publicTrace (comparePC base) (equalPC base) t

theorem comparison_eq {s' t' : Cpu} (pub : Public s s') (h : Args base s t) (h' : Args base s' t') :
    comparison base t = comparison base t' := by
  obtain ⟨stack,ptr,ext,len,_⟩ := pub
  simp only [comparison,Quic.BytesIs.X86_64.publicTrace,Quic.BytesIs.X86_64.prefixTrace,
    Quic.BytesIs.X86_64.returnTrace,h.sizes.1,h.sizes.2,h'.sizes.1,h'.sizes.2,
    h.count,h.left,h.right,h.extent,h.out,h'.count,h'.left,h'.right,h'.extent,h'.out,
    h.sp,h'.sp,spillAddress,idPtr,loc,expected,idCount,len,stack,ptr,ext]

theorem transfer (e : Entry win base s) (h : Args base s t) :
    ∃ u, Quic.BytesIs.X86_64.Invocation (comparePC base) (equalPC base) (comparison base t) t u ∧
      (comparison base t).length ≤ 461 ∧ Answered base s u := by
  obtain ⟨u,run,pc,live,_,sp,mem,_,df,bound,_⟩ :=
    Quic.BytesIs.X86_64.directTransfer _ _ _ t (h.checked e)
  have hn := idBound s
  have he := e.idBound
  have n : (Quic.BytesIs.X86_64.count t).toNat = idCount s := by
    rw [h.sizes.1,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have k : (Quic.BytesIs.X86_64.extent t).toNat = extent s := by
    rw [h.sizes.2,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  rw [n] at bound
  rw [Quic.BytesIs.X86_64.visibleMemory,n,k,h.left,h.right,h.out,
    h.values.key.resultEq e h.values.stable] at mem
  refine ⟨u,run,by unfold comparison;omega,pc,live,df.trans h.df,?_,?_,?_⟩
  · rw [sp,h.sp,spillAddress];bv_omega
  · rw [mem];exact h.values.stable.word e (by decide) _
  · rw [mem,read_write_word]

end Quic.PeerIDOk.X86_64
