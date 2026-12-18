import Proofs.QuicPeerStreamRISCV64LookupData

noncomputable section
namespace Quic.PeerStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.PeerStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.StreamFind.RISCV64 (Call Environment WordGrant)

structure LookupArgs (a : Invocation) (s : RAMMachine) (d : Call) extends LookupEnv a s d.env where
  state : d.state = a.b.state
  head : d.headWord = streamHead a.b a.input.layout
  queryPtr : d.queryWord = a.b.request + 8
  output : d.output = a.b.lookupOut .linuxRV
  physical : d.physical = a.physical (a.b.lookupOut .linuxRV)
  resume : d.resume = a.b.lookupRet .linuxRV
  table : d.tableOffset = lookupTable a.input
  query : d.query = BitVec.ofNat 64 a.input.id.val

theorem Looking.call (e : Loaded load a) (lease : LookupLease a) (c : Looking a s) :
    ∃ d : Call, LookupArgs a s d := by
  obtain ⟨env,h⟩ := c.environment e lease
  have out := outputCell e
  have allow : canWrite a.b (a.b.lookupOut .linuxRV) 8 :=
    ⟨.inr (.inr rfl),out.aligned,.inr (.inr out.write)⟩
  have tab := h.field e c (c.view.tableField a.input e.geometry)
  have query := h.wordGrant e c (.inr e.geometry.requestWords.2.1) (lookupAligned e)
    (c.view.query e.geometry a.input)
  refine ⟨⟨env,a.b.state,streamHead a.b a.input.layout,a.b.request+8,a.b.lookupOut .linuxRV,
      a.physical (a.b.lookupOut .linuxRV),a.b.lookupRet .linuxRV,lookupTable a.input,
      BitVec.ofNat 64 a.input.id.val,?_,?_,?_,?_,?_,?_,Looking.resumeAligned e,
      tab,query,?_,out.aligned,?_⟩,h,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · rw [h.entry,StreamFind.RISCV64.Environment.pc,h.base]
    simpa using c.pc
  · rw [h.entry]; exact c.arg
  · rw [h.entry]; exact c.head
  · rw [h.entry]; exact c.query
  · rw [h.entry]; exact c.dest
  · rw [h.entry]; exact c.link
  · rw [h.entry]; exact e.words _ c.frame.1.platform _ allow
  · intro i hi
    rw [h.footprint]
    exact fun bad => bad i hi rfl

def asLookup (a : Invocation) (s : RAMMachine) (d : Call) : StreamFind.RISCV64.Invocation :=
  ⟨s,d,lookupSlots a.input,a.input.layout.count,a.b.extent⟩

variable {d : Call}

theorem LookupArgs.key (e : Loaded load a) (c : Looking a s) (h : LookupArgs a s d) :
    StreamFind.RISCV64.publicKey a.calls.lookup (asLookup a s d) = searchKey a := by
  have sp : s.regs.get? .x2 = some (a.b.childSP .linuxRV) := c.sp
  simp only [StreamFind.RISCV64.publicKey,asLookup,h.state,h.head,h.queryPtr,h.output,
    h.table,h.query,sp,Option.getD_some,← e.located.lookup,← lookup_link e]
  rfl

theorem LookupArgs.slots (e : Loaded load a) (c : Looking a s) (h : LookupArgs a s d)
    (i : Address) (hi : i.toNat < a.input.layout.count) :
    WordGrant d.env (d.slotAddress i + 32) ((Quic.PeerStream.table a.input.layout (view (original a) a.b.state)).id i) ∧
    WordGrant d.env (d.slotAddress i + 24) ((Quic.PeerStream.table a.input.layout (view (original a) a.b.state)).next i) := by
  obtain ⟨id,next⟩ := c.view.slot a.input e.geometry i hi
  have eq : d.slotAddress i = slotPtr a.input i := by
    rw [StreamFind.RISCV64.Call.slotAddress,h.state,h.table]; rfl
  rw [eq]
  exact ⟨h.toLookupEnv.field e c id,h.toLookupEnv.field e c next⟩

theorem LookupArgs.ready (e : Loaded load a) (lease : LookupLease a) (c : Looking a s)
    (h : LookupArgs a s d) :
    StreamFind.RISCV64.Entry a.calls.lookup (asLookup a s d) := by
  have f := h.toLookupEnv
  refine ⟨f.entry.symm,f.base.trans e.located.lookup,h.resume.trans (lookup_link e),
    ?_,?_,?_,?_,⟨_,c.sp,e.geometry.child_aligned⟩,?_,?_,?_⟩
  · apply logicalValid a.input
    intro i hi
    obtain ⟨id,next⟩ := h.slots e c i hi
    exact ⟨id.contents,next.contents⟩
  · change WordGrant d.env d.headWord (StreamFind.head (lookupSlots a.input))
    rw [h.head]
    exact f.field e c (c.view.headField a.input e.geometry)
  · intro i hi
    unfold asLookup; dsimp only
    rw [h.table,h.state]
    exact tableLayout a.input e.geometry i hi
  · rw [h.key e c]; exact publicSpace e
  · intro i hi
    have id := (h.slots e c i hi).1
    exact ⟨id.allowed,id.initial,id.unmasked,id.aligned,rfl⟩
  · intro i hi
    have next := (h.slots e c i hi).2
    exact ⟨next.allowed,next.initial,next.unmasked,next.aligned,rfl⟩
  · simp only [asLookup,f.map]
    exact c.linked e lease

end Quic.PeerStream.RISCV64
