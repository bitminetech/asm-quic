import Expected.QuicRefStreamRV
import Proofs.QuicRefLostRISCV64Store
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




open Quic.HeapAlloc (readLE)
open Quic.RangesAdd (readWord)

theorem frame_field (e : Loaded l a)
    (view : View (buffers a) (arena a s) (arena a a.initial)) {i w : Nat}
    (fit : i+w ≤ (buffers a).extent) (positive : 0 < w) :
    let v := (buffers a).state + BitVec.ofNat 64 i
    v.toNat + w ≤ 2^64 ∧
    readLE (bytes a s) v.toNat w = readLE (arena a a.initial) i w := by
  let p := buffers a
  have pos : (p.state + BitVec.ofNat 64 i).toNat = p.state.toNat + i :=
    offset_nat e.geometry.stateValid fit positive
  have bound : p.state.toNat + p.extent ≤ 2^64 := e.geometry.stateValid
  intro v
  rw [show v.toNat = _ from pos]
  refine ⟨by rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left fit _) bound,?_⟩
  apply StreamDrop.readLE_agree
  intro j hj
  rw [Nat.add_assoc]
  exact view _ (by omega)

theorem state_read16 (h : View (buffers a) (arena a s) (arena a a.initial)) (e : Loaded l a) {i : Nat}
    (fit : i+2 ≤ (buffers a).extent) :
    let v := (buffers a).state + BitVec.ofNat 64 i
    mappedBytes (mapping a s) v 2 = BitVec.ofNat 16 (readLE (arena a a.initial) i 2) := by
  intro v
  obtain ⟨room,field⟩ := frame_field e h fit (by decide)
  rw [← field]
  rw [← mapped_readLE a s v 2 room]
  simp

theorem state_read32 (h : View (buffers a) (arena a s) (arena a a.initial)) (e : Loaded l a) {i : Nat}
    (fit : i+4 ≤ (buffers a).extent) :
    let v := (buffers a).state + BitVec.ofNat 64 i
    mappedBytes (mapping a s) v 4 = BitVec.ofNat 32 (readLE (arena a a.initial) i 4) := by
  intro v
  obtain ⟨room,field⟩ := frame_field e h fit (by decide)
  rw [← field]
  rw [← mapped_readLE a s v 4 room]
  simp

theorem state_read64 (h : View (buffers a) (arena a s) (arena a a.initial)) (e : Loaded l a) {i : Nat}
    (fit : i+8 ≤ (buffers a).extent) :
    let v := (buffers a).state + BitVec.ofNat 64 i
    mappedBytes (mapping a s) v 8 = BitVec.ofNat 64 (readLE (arena a a.initial) i 8) := by
  intro v
  obtain ⟨room,field⟩ := frame_field e h fit (by decide)
  rw [← field]
  rw [← mapped_readLE a s v 8 room]
  simp

open Sail.ConcurrencyInterfaceV1.PreSail

theorem load_u4 {a : Invocation} {load : Load .linuxRV} {s : RAMMachine}
    (entry : Loaded load a) (frame : CallFrame a s)
    (imm : BitVec 12) (rs : regidx) (rd : Nat) (pointer : Address)
    (source : (rX_bits rs).run s = .ok pointer s)
    (known : Known rd)
    (scope : canRead (buffers a) (pointer+sign_extend (m := 64) imm) 4)
    (align : (pointer+sign_extend (m := 64) imm).toNat % 4 = 0) :
    (execute_LOAD imm rs (r (BitVec.ofNat 5 rd)) true 4).run s =
      .ok (.Retire_Success ()) (put s (xreg rd)
        (word rd ((mappedBytes (mapping a s) (pointer+sign_extend (m := 64) imm) 4).setWidth 64))) := by
  obtain ⟨translate, data, unmasked, _⟩ := entry.loads s frame _ 4 scope
  have ram : OrdinaryRead (mapping a s) s (pointer+sign_extend (m := 64) imm) 4 (.Load .Data) :=
    ⟨⟨_, translate, data⟩⟩
  obtain ⟨status, mode, atStatus, mp, translation⟩ := entry.translation s frame
  have user := (entry.live s frame).1
  have access := registerWidth4Read rs source unmasked status mode atStatus mp user translation ram align
  have width : ((PreSail.assert (4 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [access]
  change (wX_bits _ (extend_value true _) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  simp only [run_bind, xregWrite _ rd known, run_pure, RETIRE_SUCCESS]
  rfl

theorem one_load_u4 {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off src dst : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    (known : ReadableReg src) (writes : WritesReg dst) (v : Address) (has : HasWord s src v)
    (imm : BitVec 12)
    (encoding : Quic.HeapFree.RISCV64.expand (expand (instructionAt off)) = .LOAD (imm, r (BitVec.ofNat 5 src), r (BitVec.ofNat 5 dst), true, 4))
    (dest : Address) (eq : v + sign_extend (m := 64) imm = dest)
    (scope : canRead (buffers a) dest 4) :
    let next := regStep load.actualEntry off s dst
      ((mappedBytes (mapping a s) dest 4).setWidth 64)
    Steps load.actualEntry [observe (address load.actualEntry off) off s] s next ∧
      At (a := a) load next (off + instructionWidth off) := by
  apply one_reg entry h site writes
  unfold executeLeaf execute
  rw [encoding]
  have f := CallFrame.trans h.frame (stage_frame a load.actualEntry off s)
  subst dest
  exact load_u4 entry f imm _ dst v (stage_reads _ _ _ _ known has) writes scope scope.2.1

def retireIndex (a : Invocation) :=
  BitVec.ofNat 64 (readLE (arena a a.initial) ((input a).toNat+4) 4)

theorem retire_read (e : Loaded l a) (h : Gate a s) :
    (mappedBytes (mapping a s) (frameRef a + 4) 4).setWidth 64 = retireIndex a := by
  have fit := ref_fit a
  have eq := state_read32 (i := (input a).toNat+4) (h.view e) e (by omega)
  have pos : (buffers a).state + BitVec.ofNat 64 ((input a).toNat+4) = frameRef a + 4 := by
    simp [frameRef,BitVec.ofNat_add,BitVec.add_assoc]
  dsimp only at eq
  rw [pos] at eq
  have bound := StreamDropRx.readLE_bound (arena a a.initial) ((input a).toNat+4) 4
  change _ < 2^32 at bound
  rw [eq]
  apply BitVec.eq_of_toNat_eq
  simp only [retireIndex,BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]

end Quic.RefLost.RISCV64
