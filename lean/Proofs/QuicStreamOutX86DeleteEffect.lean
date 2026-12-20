import Proofs.QuicStreamOutRemoveFrame
import Proofs.QuicStreamOutX86DeleteTrace

namespace Quic.StreamOut.X86_64
open X86
open Quic.Baseline Quic.StreamOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {m : Bytes} {n : Nat}

open Quic.StreamFree.Registered (wordAt)


variable {t : Cpu} {q : Quic.StreamOut.State}

theorem AtDelete.effect (h : AtDelete a m s) (e : Loaded l a)
    (data : LossImage a.b (wordAt m) q.losses)
    (pos : 0 < q.losses.count) (fit : q.losses.count ≤ 4)
    (mem : t.mem = RangesRemove.X86_64.callMemory s) :
    Removed a.b (bytes s.mem) (bytes t.mem) ∧ Framed a t := by
  have g := e.geometry
  have cap : (RangesRemove.X86_64.capacity s).toNat = 4 := by rw [(h.args e).2];rfl
  have idx : (RangesRemove.X86_64.index s).toNat = 0 := by rw [(h.args e).1];rfl
  have list : s.regs.rdi = listBase a.b := h.list
  have exactMem := RangesRemove.X86_64.byte_bridge s (by rw [list,cap];exact g.lossValid)
  rw [idx,cap,list,← mem] at exactMem
  have effect : Removed a.b (bytes s.mem) (bytes t.mem) :=
    fun v => congrFun exactMem v.toNat
  refine ⟨effect,h.frame.extend ?_⟩
  intro v away
  have same := effect.outside (q := q) g h.bank data pos fit v away
  rw [byteAtAddress,byteAtAddress] at same
  exact congrArg UInt8.toBitVec same

end Quic.StreamOut.X86_64
