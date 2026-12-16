import Proofs.QuicRefLostRISCV64Byte
import Proofs.QuicRefLostGeometry

noncomputable section
namespace Quic.RefLost.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefLost.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}



structure Gate (a : Invocation) (s : RAMMachine) : Prop extends Control a s where
  state : HasWord s 10 ((buffers a).state)
  arg : HasWord s 11 ((buffers a).request)
  base : HasWord s 9 ((buffers a).state)
  refPtr : HasWord s 8 (frameRef a)
  scratch : Scratch s
  connPtr : HasWord s 18 (connection a)
  stack : MemoryFrame ((buffers a).stackWrite .linuxRV).Contains (bytes a a.initial) (bytes a s)

structure Tagged (a : Invocation) (s : RAMMachine) : Prop extends Gate a s where
  pc : s.regs.get? .PC = some (address (buffers a).entry 38)
  value : HasWord s 5 ((tag a).toBitVec.setWidth 64)

def tagEvent (p : Buffers) (ref : Address) : Event :=
  event p 34 [(.read,ref,1)]

theorem read_tag (e : Loaded l a) (h : Located a s) :
    ∃ t, Steps (buffers a).entry [tagEvent (buffers a) (frameRef a)] s t ∧ Tagged a t := by
  let p := buffers a
  have base : p.entry = l.actualEntry := buffer_entry e
  have pc : At (a := a) l s 34 := ⟨by rw [← base]; exact h.pc,h.fixed⟩
  have grant : canRead p (frameRef a) 1 :=
    ⟨Or.inl rfl,Nat.mod_one _,Or.inl (by simpa using ref_scope e 0 1 (by decide) (by decide))⟩
  have rd := one_load_u1 (src := 8) (dst := 5) e pc (by decide) (by decide) (by decide)
    (frameRef a) h.refPtr 0 rfl (frameRef a) (by change frameRef a + 0 = _; simp) grant
  have value : mappedBytes (mapping a s) (frameRef a) 1 = (tag a).toBitVec := by
    rw [← tag_byte e h.stack]
    simp [mappedBytes,mapping,bytes,mappedBytesView,BitVec.ofNat_toNat]
    rw [if_pos (frameRef a).isLt]
  dsimp only at rd
  rw [value] at rd
  have x8 : s.regs.get? .x8 = some (frameRef a) := h.refPtr
  have obs : observe (address l.actualEntry 34) 34 s = tagEvent p (frameRef a) := by
    unfold tagEvent event
    rw [base]
    simp [observe,reg,x8]
  rw [obs] at rd
  rw [buffer_entry e]
  refine ⟨_,rd.1,⟨⟨regStep_keeps h.sp (by decide) (by decide) (by decide),rd.2.frame,h.saved,h.writes⟩,
    regStep_keeps h.state (by decide) (by decide) (by decide),
    regStep_keeps h.arg (by decide) (by decide) (by decide),
    regStep_keeps h.base (by decide) (by decide) (by decide),
    regStep_keeps h.refPtr (by decide) (by decide) (by decide),
    h.scratch.regStep,regStep_keeps h.connPtr (by decide) (by decide) (by decide),h.stack⟩,?_,word_set (by decide) _⟩
  rw [buffer_entry e]
  exact rd.2.pc

end Quic.RefLost.RISCV64
