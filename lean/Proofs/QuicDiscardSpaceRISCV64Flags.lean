import Proofs.QuicDiscardSpaceMask
import Proofs.QuicDiscardSpaceRISCV64SpaceFound
import Proofs.QuicDiscardSpaceGeometry

noncomputable section
namespace Quic.DiscardSpace.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}



def req (a : Invocation) := DropSpaceRecords.decode (requestBytes (bytes a a.initial) (buffers a))
def pn (a : Invocation) := connection a + spaceResult a
def flags (a : Invocation) := RangesAdd.readWord (arena a a.initial) (DiscardSpace.space (req a))
def repeated (a : Invocation) := discarded (arena a a.initial) (req a)

theorem pn_field (a : Invocation) (d : Nat) (fit : d+8 ≤ 496) (al : d%8 = 0) :
    Field (buffers a) (pn a + BitVec.ofNat 64 d) (DiscardSpace.space (req a) + d) := by
  have eq : (space a).toNat = spaceIndex (bytes a a.initial) (buffers a) := space_nat _ _
  unfold pn spaceResult DiscardSpace.space req connection
  simp only [DropSpaceRecords.decode]
  rw [eq]
  have f := Input.spaceField (mem := (bytes a a.initial)) (p := buffers a) a.input d fit al
  unfold connIndex spaceIndex at f
  unfold spaceIndex
  exact f

theorem flag_field (a : Invocation) : Field (buffers a) (pn a) (DiscardSpace.space (req a)) := by
  exact drop_zero (pn_field a 0 (by decide) (by decide))

theorem flag_mask (a : Invocation) : (flags a &&& 4 != 0) = repeated a :=
  discard_mask (arena a a.initial) (req a)

theorem one_andi {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off src dst : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    (known : ReadableReg src) (writes : WritesReg dst) (v : Address) (has : HasWord s src v)
    (imm : BitVec 12)
    (encoding : Quic.HeapFree.RISCV64.expand (expand (instructionAt off)) = .ITYPE (imm, r (BitVec.ofNat 5 src), r (BitVec.ofNat 5 dst), .ANDI)) :
    Steps load.actualEntry [observe (address load.actualEntry off) off s] s
        (regStep load.actualEntry off s dst (v &&& sign_extend (m := 64) imm)) ∧
      At (a := a) load (regStep load.actualEntry off s dst (v &&& sign_extend (m := 64) imm)) (off + instructionWidth off) := by
  apply one_reg entry h site writes
  unfold executeLeaf execute
  rw [encoding]
  simp only [run_bind,run_pure,execute_ITYPE,stage_reads _ _ _ _ known has]
  erw [xregWrite _ dst writes]
  rfl

end Quic.DiscardSpace.Machine.RISCV64
