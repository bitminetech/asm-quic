import Expected.QuicRefAckedRISCV64Child
import Proofs.QuicRefAckedTransfer
import Proofs.QuicRefAckedRISCV64StreamStart
import Proofs.QuicRefAckedGeometry

noncomputable section
namespace Quic.RefAcked.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}




variable {d : Children l}

theorem StreamStart.args (h : StreamStart a s) (e : Loaded l a) (d : Children l) :
    streamArgs a d s = streamBuffers d (buffers a) := by
  have b := bound_calls e d
  unfold streamArgs streamBuffers
  rw [continuation_eq b]
  have st : s.regs.get? .x10 = some (buffers a).state := h.state
  have req : s.regs.get? .x11 = some ((buffers a).arg .linuxRV) := h.request
  have sp : s.regs.get? .x2 = some (frame (buffers a)) := h.sp
  have ra : s.regs.get? .x1 = some (linkPC (buffers a) .stream) := h.link
  simp only [reg,st,req,sp,ra,Option.getD_some]
  rw [show (buffers a).childSP .linuxRV = frame (buffers a) from BitVec.sub_zero _];rfl

theorem get_word (g : Geometry .linuxRV p) (m : Bytes) (i : Nat) (fit : i+8 ≤ 32) :
    RangesAdd.readWord m ((p.arg .linuxRV).toNat + i) = getLocal p m i := by
  have nat := offset_nat g.arg_valid fit (by decide : 0 < 8)
  change (p.arg .linuxRV + BitVec.ofNat 64 i).toNat = (p.arg .linuxRV).toNat + i at nat
  have addr : localWord p i = p.arg .linuxRV + BitVec.ofNat 64 i := by
    rw [local_arg,localWord,localWord,slot,slot,Nat.add_zero,BitVec.ofNat_add,BitVec.add_assoc]
  rw [getLocal,addr]
  rw [wordAt,nat]
  apply BitVec.eq_of_toNat_eq
  rw [StreamAdvance.wordNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
  rw [← StreamAdvance.wordNat]
  exact BitVec.isLt _

theorem StreamStart.transfer (h : StreamStart a s) (e : Loaded l a) (d : Children l)
    (kind : tag a = 2) (live : answer a ≠ 0) :
    Transfer a.input (packet a) (bytes a s) (streamArgs a d s) := by
  rw [h.args e d]
  refine ⟨rfl,?_,?_,?_⟩
  · exact h.stack.state e.geometry
  · let p := buffers a
    let m := bytes a s
    change StreamAcked.requestAt m (p.arg .linuxRV).toNat = packet a
    have w := get_word e.geometry (bytes a s)
    unfold StreamAcked.requestAt m p
    rw [show ((buffers a).arg .linuxRV).toNat = ((buffers a).arg .linuxRV).toNat+0 from rfl,
      w 0 (by decide),w 8 (by decide),w 16 (by decide),w 24 (by decide),
      h.packed.stream,h.packed.start,h.packed.length,h.packed.fin]
    rfl
  · change action (arena a a.initial) (input a).toNat = _
    change lookup (arena a a.initial) (input a).toNat ≠ 0 at live
    unfold tag at kind
    simp only [action,kind,if_neg live]
    rfl

end Quic.RefAcked.RISCV64
