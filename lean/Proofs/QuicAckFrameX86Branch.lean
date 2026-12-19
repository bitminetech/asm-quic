import Proofs.QuicAckFrameX86Enter

namespace Quic.AckFrame.X86_64

open X86
open Quic.Baseline Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu}
    {k : Fin 6} {v : Varint}


variable {off : Nat}
open Quic.Put24.Contract (Profile)
def copyLog (p : Profile) (b : Buffers) (k : Fin 6) (off n : Nat) :=
  enterLog p b k ++ walkLog p b k off 0 n

theorem copy (e : Loaded l a) {base : Cpu} (h : Encoded a k v (dest a.b off) base s)
    (df : s.flags.df = false) (fit : off + (Varint.encodeList v).length ≤ 1184) :
    ∃ t, Runs a (copyLog os.profile a.b k off (Varint.encodeList v).length) s t ∧
      Copied a k v off s t := by
  obtain ⟨u,r,p⟩ := enter e h df fit
  obtain ⟨t,path,c⟩ := walk e _ p (Nat.zero_add _)
  exact ⟨t,r.append path,c⟩

def finishLog (b : Buffers) (k : Fin 6) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (putBegin k + 65),3,[]⟩]

theorem finish (e : Loaded l a) (c : Copied a k v off s t) :
    ∃ u, Runs a (finishLog a.b k) t u ∧ At a u (putBegin k + 68) ∧
      u.regs.rax = dest a.b (off+(Varint.encodeList v).length) ∧
      u.regs.rsp = a.b.fp os.profile ∧ Copying os.profile a.b (bytes s.mem) (bytes u.mem) off v (Varint.encodeList v).length ∧
      Quic.HeapFree.X86_64.ambient u = Quic.HeapFree.X86_64.ambient s ∧
      ∀ j, Quic.HeapFree.X86_64.preserved j → u.regs.get j = s.regs.get j := by
  have run := putAt65 e c.pc
  refine ⟨op4889f8 t,?_,⟨?_,c.pc.live,c.pc.frame⟩,c.dst,c.sp,c.data,c.ambient,?_⟩
  · simp only [observe,c.pc.pc] at run
    exact run
  · change t.rip + BitVec.ofNat 64 3 = _
    rw [c.pc.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  · intro j hj
    refine Eq.trans ?_ (c.kept j hj)
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

end Quic.AckFrame.X86_64
