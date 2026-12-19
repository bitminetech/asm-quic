import Expected.QuicDerTimeRISCV64Machine
import Proofs.QuicDerTimeRISCV64Children
import Proofs.QuicDerTimeGrants

noncomputable section
namespace Quic.DerTime.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapFree.RISCV64 (mappedRead)
open Quic.Put24.Contract (Load)
open Quic.DerTime.Registered

variable {a : Invocation} {l : Load .linuxRV} {s : RAMMachine} {i : Nat} {bs : List UInt8}

structure Staged (a : Invocation) (s : RAMMachine) (i : Nat) (bs : List UInt8) : Prop where
  pc : s.regs.get? .PC = some a.b.digitsEntry
  stack : s.regs.get? .x2 = some (a.b.childSP .linuxRV)
  link : s.regs.get? .x1 = some (a.b.resume .linuxRV)
  frame : PlatformFrame a s
  span : s.regs.get? .x10 = some (a.b.stage .linuxRV + 8)
  count : s.regs.get? .x11 = some (a.b.stage .linuxRV)
  dest : s.regs.get? .x12 = some (a.b.field .linuxRV i)
  extent : (guest a s i).count = bs.length
  content : DerDigits.slice (mappedRead a.physical s) (a.b.stage .linuxRV + 8) bs.length = bs

set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

theorem outputGrant (g : Geometry .linuxRV a.b) (hi : i < 6) :
    canWrite a.b (a.b.field .linuxRV i) 8 := by
  refine ⟨.inr (.inr rfl),?_,.inr (g.fieldWrite hi)⟩
  rw [g.fieldOffset hi]
  have := g.facts.alignment
  omega

theorem safeStage (e : Loaded l a) (hi : i < 6) (j : Nat) (hj : j < 8) :
    ¬ protectedStage a (DerDigits.address (a.physical (a.b.field .linuxRV i)) j).toNat := by
  have g := e.geometry
  have write := outputGrant g hi
  unfold DerDigits.address
  rw [← e.writeLinear _ _ write j hj]
  rintro (bad | ⟨k,lt,eq⟩)
  · exact e.writesApart _ _ write j hj bad
  have same := e.writeInjective _ _ _ write j hj (BitVec.eq_of_toNat_eq eq)
  have h := congrArg BitVec.toNat same
  rw [g.fieldByte hi hj,g.stageOffset (by omega)] at h
  omega

theorem noSynonym (e : Loaded l a) (hi : i < 6) (v : Address)
    (out : ¬ (DerDigits.region (a.b.field .linuxRV i) 8).Contains v) (j : Nat) (hj : j < 8) :
    a.physical v ≠ DerDigits.address (a.physical (a.b.field .linuxRV i)) j := by
  have g := e.geometry
  have write := outputGrant g hi
  unfold DerDigits.address
  rw [← e.writeLinear _ _ write j hj]
  intro eq
  have same := e.writeInjective _ _ _ write j hj eq.symm
  apply out
  rw [←same]
  simp only [DerDigits.region,Quic.Baseline.Region.Contains,g.fieldByte hi hj,g.fieldOffset hi]
  omega

theorem stagedEntry (e : Loaded l a) (hi : i < 6) (len : bs.length ≤ 4) (h : Staged a s i bs) :
    Quic.DerDigits.RISCV64.key a.callee (guest a s i) = fieldKey .linuxRV a.b i bs ∧
    Quic.DerDigits.RISCV64.Loaded a.callee (guest a s i) := by
  have r := e.link
  have g := e.geometry
  have key : Quic.DerDigits.RISCV64.key a.callee (guest a s i) = fieldKey .linuxRV a.b i bs := by
    unfold Quic.DerDigits.RISCV64.key fieldKey
    rw [←r.child,r.resume,h.extent]
    exact congrArg (fun bytes => fieldKey .linuxRV a.b i bytes) h.content
  obtain ⟨misa,supervisor,machineCfg,mode,_⟩ := e.live s h.frame
  obtain ⟨st,tm,ms,mprv,tr⟩ := e.translation s h.frame.regs
  have write := outputGrant g hi
  have read (v : Address) (n : Nat) (grant : canRead a.b v n) :
      Quic.DerDigits.RISCV64.ReadGrant (guest a s i) s v n := by
    obtain ⟨ta,rd,unmask,_⟩ := e.reads s h.frame v n grant
    exact ⟨unmask,⟨⟨_,ta,rd⟩⟩⟩
  refine ⟨key,r.identity.1,r.identity.2,?_,?_,?_,h.stack,h.span,h.count,h.dest,mode,
    ⟨st,ms,mprv⟩,⟨tm,tr⟩,misa,supervisor,machineCfg,?_,g.facts.aligned,?_,trivial,?_,?_,?_,?_,
    e.words s h.frame _ write,e.stableStage s h.frame i hi (h.extent ▸ len),e.stableWrite s h.frame i hi (h.extent ▸ len),
    e.writeLinear _ _ write,safeStage e hi,noSynonym e hi⟩
  · rw [key]; exact g.fieldCall hi bs len
  · rw [←r.child]; exact h.pc
  · rw [r.resume]; exact h.link
  · rw [←r.child]; exact e.aligned (a.b.parser .linuxRV) (by simp [Buffers.images])
  · rw [r.resume]
    have aligned : a.b.entry.toNat % 4 = 0 := e.aligned _ List.mem_cons_self
    change (a.b.entry + 154).toNat % 2 = 0
    have pos : (a.b.entry + 154).toNat = a.b.entry.toNat + 154 :=
      HeapAlloc.Registered.offset_nat g.codeValid (d := 154) (w := 1) (by change 154 + 1 ≤ rvImage.length; decide +kernel) (by decide)
    rw [pos]
    omega
  · rw [←r.child,r.resume]; exact g.resumeOutside
  · rw [←r.child]; exact e.parserFetch s h.frame
  · exact read _ _ ⟨.inr (.inr rfl),g.facts.alignment,.inr (.inr g.countInside)⟩
  · rw [key]
    exact g.spanBorrow hi len (fun v inside => read v 1
      ⟨.inl rfl,Nat.mod_one _,.inr (.inr inside)⟩)

end Quic.DerTime.RISCV64
