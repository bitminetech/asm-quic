import Proofs.QuicStreamOutRISCV64IndexRun

noncomputable section
namespace Quic.StreamOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
variable {t : RAMMachine}

def returnedSlots (a : Invocation) : List (Nat × Address) :=
  (120,a.b.q.slot.toBitVec.setWidth 64)::indexSlots a

structure AfterIndex {l : Load .linuxRV} (a : Invocation) (t : RAMMachine) : Prop where
  atSite : At (a := a) l t 82
  bank : Installed .linuxRV a.b (bytes a a.initial) (bytes a t) (returnedSlots a)
  sp : HasWord t 2 (a.b.fp .linuxRV)
  arena : HasWord t 25 (a.b.arena)
  packet : HasWord t 21 (a.b.packet)
  stream : HasWord t 18 (a.b.stream)
  connection : HasWord t 9 (a.b.connection)
  cursor : HasWord t 19 (a.b.cursor)
  limit : HasWord t 20 (a.b.cursor + BitVec.ofNat 64 a.b.q.room)
  report : HasWord t 26 (a.b.report)
  space : HasWord t 24 (a.b.request+16)
  start : HasWord t 27 (a.b.cursor)

theorem afterIndex (e : Loaded l a) (h : LiveIndex a s) (done : IndexResult a s t) :
    AfterIndex (l := l) a t := by
  have g := e.geometry
  have addr : indexOutput .linuxRV a.b = cell .linuxRV a.b 120 := by
    rfl
  have wr := g.indexWrite
  have ok : canWrite a.b (indexOutput .linuxRV a.b) 8 :=
    ⟨by decide,g.indexAligned.2,wr⟩
  have memory : t.mem = (patch s (a.physical (indexOutput .linuxRV a.b)) 8
      (a.b.q.slot.toBitVec.setWidth (8*8))).mem := done.memory
  have resident := patch_frame e s _ _ (a.b.q.slot.toBitVec.setWidth (8*8)) ok
  have returned : ResidentFrame a.footprint s t := by
    refine ⟨?_,?_,?_⟩
    · intro q away
      symm
      apply done.kept <;> intro eq <;> subst q <;> apply away <;> simp [ScratchRegister]
    · intro i hi
      rw [memory];exact resident.2 i hi
    · intro i hi
      rw [memory];exact resident.retains i hi
  have frame := h.frame.trans returned done.present
  have mem : bytes a t = written (bytes a s) (indexOutput .linuxRV a.b)
      (a.b.q.slot.toBitVec.setWidth 64) := by
    rw [bytes_mem_congr memory]
    exact store_bytes e (g.writeValid wr) ok _
  have pc : t.regs.get? .PC = some (address l.actualEntry 82) := by
    rw [address,← e.located.entry]
    exact done.pc
  have keep (i : Nat) (v : Address) (src : HasWord s i v)
      (ok : xreg i ≠ .PC ∧ xreg i ≠ .nextPC ∧ xreg i ≠ .x10 ∧ xreg i ≠ .x13 ∧
        xreg i ≠ .x14 ∧ xreg i ≠ .x15) : HasWord t i v := by
    obtain ⟨h0,h1,h2,h3,h4,h5⟩ := ok
    unfold HasWord at *
    rw [done.kept _ h0 h1 h2 h3 h4 h5]
    exact src
  rw [addr] at mem
  have bank : Installed .linuxRV a.b (bytes a a.initial) (bytes a t) (returnedSlots a) :=
    h.bank.push (i := 120) (w := a.b.q.slot.toBitVec.setWidth 64) g
      (by decide) (by decide) (by simp [indexSlots,saved]) mem
  have top : HasWord t 2 (a.b.fp .linuxRV) := by
    have eq := keep _ _ h.sp (by decide)
    rw [childSP,show Quic.Put24.Contract.Profile.linuxRV.stack = 0 from rfl] at eq
    simpa using eq
  exact ⟨⟨pc,frame⟩,bank,top,keep _ _ h.arena (by decide),
    keep _ _ h.packet (by decide),
    keep _ _ h.stream (by decide),
    keep _ _ h.connection (by decide),
    keep _ _ h.cursor (by decide),
    keep _ _ h.limit (by decide),
    keep _ _ h.report (by decide),
    keep _ _ h.space (by decide),
    keep _ _ h.start (by decide)⟩

def indexedLog (a : Invocation) (rest : Children RAMMachine) :
    List (Observation (indexChild a rest).Log) :=
  (indexEntryLog a).map Observation.step ++ [.nested .index (.inl (lookupTrace a.b))]

theorem indexed (e : Loaded l a) (img : IndexImage a) (rest : Children RAMMachine) :
    ∃ t, Route engine .linuxRV a.b (indexChild a rest) (indexedLog a rest) a.initial t ∧
      AfterIndex (l := l) a t ∧ StreamIndex.Registered.Footprint .linuxRV (lookupKey a.b) := by
  obtain ⟨u,head,h⟩ := launchIndex e (indexChild a rest) img.aligned
  obtain ⟨t,tail,done,safe⟩ := runIndex e img rest h
  exact ⟨t,.append head tail,afterIndex e h done,safe⟩

end Quic.StreamOut.RISCV64
