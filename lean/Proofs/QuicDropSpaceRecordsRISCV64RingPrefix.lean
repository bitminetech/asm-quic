import Proofs.QuicDropSpaceRecordsRISCV64Config
import Proofs.QuicDropSpaceRecordsRISCV64Ring

noncomputable section
namespace Quic.DropSpaceRecords.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Vget (TraceEvent relativeAddress)
open Quic.Put24.Contract (Load)
open Registered (Public Input Loan Buffers Loaded Valid Mirrors Fits)
set_option maxRecDepth 50000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

open Quic.CloseTimer.RISCV64 (wordRegs)
variable {g : Guest} {m t : RAMMachine}

open Registered (w wn offset conn position)
variable {d : Bytes} {i : Nat}

open Quic.RingTidy.RISCV64 (Call PrefixLoadGrant prefixNext prefixStage ScanPlatform ScanFrame scanPC)

theorem Last.loads (f : Last g m) (h : Platform g) :
    let c := tidyCall g m
    PrefixLoadGrant c.mapping c.entry c.base c.metadata 0 0x6110 0x6514 ∧
    PrefixLoadGrant c.mapping c.first (c.base+2) c.metadata 8 0x6514 0x6918 ∧
    PrefixLoadGrant c.mapping c.second (c.base+2+2) c.metadata 16 0x6918 0xcf11 := by
  let c := tidyCall g m
  have first : Current g (doneData g) c.first := f.prefixNextAt _ .x12 _ (by decide) (by decide)
  have second : Current g (doneData g) c.second := first.prefixNextAt _ .x13 _ (by decide) (by decide)
  have x1 : c.first.regs.get? .x10 = some (connection g.key+2200) := by
    simp (disch := decide) only [Call.first,prefixNext,prefixStage,read_put_other]
    exact f.arg
  have x2 : c.second.regs.get? .x10 = some (connection g.key+2200) := by
    simp (disch := decide) only [Call.second,prefixNext,prefixStage,read_put_other,x1]
  have add : c.base+2+2 = c.base+4 := by simp [BitVec.add_assoc]
  refine ⟨?_,?_,?_⟩
  · exact prefixRead h f.toFrame (j := 2200) rfl f.entry f.arg
      (by simp) (by decide) (by decide) (by
        have fetch := h.ring _ _ f.toFrame f.toFrame ⟨0,by decide⟩
        change InitialFetchGranules _ _ (g.base-48+0#64) 0x6110 0x6514 at fetch
        simpa using fetch) (h.evenChild 48 (by decide))
  · exact prefixRead h first.toFrame (j := 2208) rfl (read_put _ _ _) x1
      (by simp [BitVec.add_assoc]) (by decide) (by decide)
      (h.ring _ _ f.toFrame first.toFrame ⟨1,by decide⟩) (h.evenAt 48 (by decide) 2 (by decide))
  · exact prefixRead h second.toFrame (j := 2216) rfl (read_put _ _ _) x2
      (by simp [BitVec.add_assoc]) (by decide) (by decide)
      (by change InitialFetchGranules _ _ (c.base+2+2) _ _;rw [add]
          exact h.ring _ _ f.toFrame second.toFrame ⟨2,by decide⟩)
      (by change Sail.BitVec.access (c.base+2+2) 0 = 0#1;rw [add];exact h.evenAt 48 (by decide) 4 (by decide))

theorem Last.scanReady (f : Last g m) (h : Platform g) :
    let c := tidyCall g m
    ScanPlatform c.mapping c.prefix c.base c.records c.capacity := by
  refine ⟨fun s frame j _ => h.ring _ _ f.toFrame (f.scan frame).toFrame j,
    h.evenAt 48 (by decide),fun _ sf => h.zca _ (f.scan sf).toFrame,
    fun _ sf => h.landing _ (f.scan sf).toFrame,?_⟩
  rintro s a sf ⟨j,lt,rfl⟩ _ _
  rw [(f.dimensions h.toGrants).1] at lt
  have room : g.a.r.records+128*j+16+8 ≤ g.extent := h.valid.slot lt
  have al : (g.a.r.records+128*j+16)%8 = 0 := by have := h.valid.layout.recordsAligned;omega
  have fs := (f.scan sf).toFrame
  obtain ⟨read,unmasked⟩ := h.read _ fs (outAt g (g.a.r.records+128*j+16)) 8
    ⟨rfl,.inl (.inr ⟨_,room,al,rfl⟩)⟩
  have view : g.view s = (tidyCall g m).mapping := by
    change g.view s = g.view m
    have eq : s.mem = m.mem := sf.2
    unfold Guest.view Guest.read
    rw [eq]
  rw [view] at read
  have address : (tidyCall g m).records + (BitVec.ofNat 64 j <<< 7) + 16 =
      outAt g (g.a.r.records+128*j+16) := Registered.slotAddr g.out g.a.r j
  rw [address]
  exact ⟨read,h.alignedRAM room al,unmasked,⟨_,(fs.regs _ (by decide)).trans h.statusReg,h.mp⟩,
    (fs.regs _ (by decide)).trans h.privilege,h.mode _ fs⟩

end Quic.DropSpaceRecords.RISCV64
