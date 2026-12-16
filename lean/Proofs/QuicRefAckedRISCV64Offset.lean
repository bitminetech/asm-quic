import Proofs.QuicRefAckedRISCV64Packet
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



theorem one_slli {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off src dst : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    (known : ReadableReg src) (writes : WritesReg dst) (v : Address) (has : HasWord s src v)
    (imm : BitVec 6)
    (encoding : Quic.HeapFree.RISCV64.expand (expand (instructionAt off)) = .SHIFTIOP (imm, r (BitVec.ofNat 5 src), r (BitVec.ofNat 5 dst), .SLLI)) :
    Steps load.actualEntry [observe (address load.actualEntry off) off s] s
        (regStep load.actualEntry off s dst (v <<< imm.toNat)) ∧
      At (a := a) load (regStep load.actualEntry off s dst (v <<< imm.toNat)) (off + instructionWidth off) := by
  apply one_reg entry h site writes
  unfold executeLeaf Quic.HeapFree.RISCV64.executeLeaf
  rw [encoding]
  have r1 := stage_reads load.actualEntry off src _ known has
  simp only [execute_SHIFTIOP,run_bind,r1,run_pure]
  have count : Sail.BitVec.extractLsb imm ((↑Functions.log2_xlen : Int) - 1).toNat 0 = imm :=
    BitVec.extractLsb'_eq_self
  rw [count]
  erw [show Sail.shift_bits_left v imm = v <<< imm.toNat from rfl]
  rw [xregWrite _ dst writes]
  rfl

theorem one_srli {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off src dst : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    (known : ReadableReg src) (writes : WritesReg dst) (v : Address) (has : HasWord s src v)
    (imm : BitVec 6)
    (encoding : Quic.HeapFree.RISCV64.expand (expand (instructionAt off)) = .SHIFTIOP (imm, r (BitVec.ofNat 5 src), r (BitVec.ofNat 5 dst), .SRLI)) :
    Steps load.actualEntry [observe (address load.actualEntry off) off s] s
        (regStep load.actualEntry off s dst (v >>> imm.toNat)) ∧
      At (a := a) load (regStep load.actualEntry off s dst (v >>> imm.toNat)) (off + instructionWidth off) := by
  apply one_reg entry h site writes
  unfold executeLeaf Quic.HeapFree.RISCV64.executeLeaf
  rw [encoding]
  have r1 := stage_reads load.actualEntry off src _ known has
  simp only [execute_SHIFTIOP,run_bind,r1,run_pure]
  have count : Sail.BitVec.extractLsb imm ((↑Functions.log2_xlen : Int) - 1).toNat 0 = imm :=
    BitVec.extractLsb'_eq_self
  rw [count]
  erw [xregWrite _ dst writes]
  rfl

theorem one_andi {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off src dst : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    (known : ReadableReg src) (writes : WritesReg dst) (v : Address) (has : HasWord s src v)
    (imm : BitVec 12)
    (encoding : Quic.HeapFree.RISCV64.expand (expand (instructionAt off)) = .ITYPE (imm, r (BitVec.ofNat 5 src), r (BitVec.ofNat 5 dst), .ANDI)) :
    Steps load.actualEntry [observe (address load.actualEntry off) off s] s
        (regStep load.actualEntry off s dst (v &&& sign_extend (m := 64) imm)) ∧
      At (a := a) load (regStep load.actualEntry off s dst (v &&& sign_extend (m := 64) imm)) (off + instructionWidth off) := by
  apply one_reg entry h site writes
  unfold executeLeaf Quic.HeapFree.RISCV64.executeLeaf
  rw [encoding]
  simp only [run_bind,run_pure,execute_ITYPE,stage_reads _ _ _ _ known has]
  erw [xregWrite _ dst writes]
  rfl


theorem Selected.changed {b : Address} {off dst : Nat} {v : Address} (h : Selected a s)
    (ok : dst = 11 ∨ dst = 12 ∨ dst = 13)
    (f : CallFrame a (regStep b off s dst v)) : Selected a (regStep b off s dst v) := by
  rcases ok with rfl|rfl|rfl
  all_goals
    exact ⟨⟨regStep_keeps h.sp (by decide) (by decide) (by decide),f,h.saved,h.writes⟩,
      regStep_keeps h.base (by decide) (by decide) (by decide),
      regStep_keeps h.refPtr (by decide) (by decide) (by decide),h.stack,h.scratch.regStep,
      regStep_keeps h.result (by decide) (by decide) (by decide),h.first⟩

structure OffsetReady (a : Invocation) (s : RAMMachine) : Prop extends Selected a s where
  pc : AtSite a s 70
  startValue : HasWord s 11 (packet a).start

def offsetTrace (p : Buffers) (ref : Address) : List Event :=
  [event p 64 [(.read,ref+8,8)],event p 66,event p 68]

theorem offset_run (e : Loaded l a) (h : Selected a s)
    (pc : AtSite a s 64) :
    ∃ t, Steps (buffers a).entry (offsetTrace (buffers a) (frameRef a)) s t ∧ OffsetReady a t := by
  let p := buffers a
  have base : p.entry = l.actualEntry := buffer_entry e
  have c : At (a := a) l s 64 := ⟨by rw [← base];exact pc,h.fixed⟩
  have al : (frameRef a+8).toNat % 8 = 0 := by
    have st := e.geometry.aligned.1
    have ptr : (input a).toNat % 8 = 0 := a.input.layout.refAligned
    change (frameRef a + 8#64).toNat % 8 = 0
    rw [BitVec.toNat_add,ref_nat e,BitVec.toNat_ofNat];omega
  have rd := one_load8 (src := 8) (dst := 11) e c (by decide) (by decide) (by decide)
    (frameRef a) h.refPtr 8 rfl (frameRef a + 8) rfl
    ⟨by decide,al,.inl (ref_scope e 8 8 (by decide) (by decide))⟩
  dsimp only at rd
  rw [h.start e] at rd
  let u := regStep l.actualEntry 64 s 11 (packedStart a)
  have cu : At (a := a) l u 66 := rd.2
  have hu : Selected a u := h.changed (by decide) cu.frame
  have sh := one_slli (src := 11) (dst := 11) e cu (by decide) (by decide) (by decide)
    (packedStart a) (word_set (by decide) _) 16 rfl
  let v := regStep l.actualEntry 66 u 11 (packedStart a <<< (16 : Nat))
  have cv : At (a := a) l v 68 := sh.2
  have hv : Selected a v := hu.changed (by decide) cv.frame
  have sr := one_srli (src := 11) (dst := 11) e cv (by decide) (by decide) (by decide)
    (packedStart a <<< (16 : Nat)) (word_set (by decide) _) 16 rfl
  let t := regStep l.actualEntry 68 v 11 ((packedStart a <<< (16 : Nat)) >>> (16 : Nat))
  have ct : At (a := a) l t 70 := sr.2
  refine ⟨t,?_,hv.changed (by decide) ct.frame,?_,?_⟩
  · have x8 : s.regs.get? .x8 = some (frameRef a) := h.refPtr
    have obs : observe (address l.actualEntry 64) 64 s = event p 64 [(.read,frameRef a+8,8)] := by
      unfold event
      rw [base];simp [observe,reg,x8]
    rw [obs] at rd
    have path := rd.1.append (sh.1.append sr.1)
    unfold event at path
    rw [base] at path
    unfold offsetTrace event
    rw [buffer_entry e];exact path
  · unfold AtSite
    rw [buffer_entry e];exact ct.pc
  · rw [← packed_start]
    exact word_set (by decide) _

end Quic.RefAcked.RISCV64
