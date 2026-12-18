import Proofs.QuicPeerStreamRISCV64LookupLink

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

def searchKey (a : Invocation) : StreamFind.Registered.Public :=
  lookupKey .linuxRV a.b a.input.layout a.input.id a.input.members (view (original a) a.b.state)

theorem outputCell (e : Loaded load a) :
    Cell .linuxRV a.b (a.b.lookupOut .linuxRV) := by
  apply e.geometry.cell (d := localAt .linuxRV + 8)
  · rw [Buffers.lookupOut,Geometry.local_eq,BitVec.ofNat_add,BitVec.add_assoc]; rfl
  · decide
  · decide

theorem lookupAligned (e : Loaded load a) : (a.b.request+8).toNat % 8 = 0 := by
  rw [e.geometry.requestWords.2.2]
  have := e.geometry.requestAlign
  omega

theorem publicSpace (e : Loaded load a) :
    StreamFind.Registered.Extents .linuxRV (searchKey a) :=
  lookupSpace e.geometry a.input.input.bounds _ _ _

open Quic.StreamFind.RISCV64 (Environment WordGrant)

structure LookupEnv (a : Invocation) (s : RAMMachine) (env : Environment) : Prop where
  entry : env.entry = s
  base : env.base = a.b.lookup
  map : env.mapping = mapping a s
  footprint : env.footprint = lookupFoot a
  scope : env.scope = lookupScope a

theorem Looking.environment (e : Loaded load a) (grant : LookupLease a) (c : Looking a s) :
    ∃ env, LookupEnv a s env := by
  have p := c.frame.1.platform
  obtain ⟨status,mode,mstatus,mprv,modeSet⟩ := e.translation s p.regs
  obtain ⟨misa,senvcfg,menvcfg,user,_⟩ := e.live s p
  have al := lookup_aligned e
  refine ⟨⟨s,a.b.lookup,mapping a s,lookupFoot a,lookupScope a,grant.stable s p,
    status,mode,mstatus,mprv,user,modeSet,misa,senvcfg,menvcfg,by omega,
    grant.code s p,?_⟩,rfl,rfl,rfl,rfl,rfl⟩
  intro row h
  exact ⟨.inl ⟨rfl,row,h,.inl ⟨rfl,.inr rfl⟩⟩,
    .inl ⟨rfl,row,h,.inl ⟨rfl,.inl rfl⟩⟩,.inl ⟨rfl,row,h,.inr ⟨rfl,rfl⟩⟩⟩

variable {env : Environment} {v data : Address}

theorem LookupEnv.wordGrant (e : Loaded load a) (c : Looking a s) (f : LookupEnv a s env)
    (hit : inside a.b.arena v 8 ∨ inside a.b.input v 8) (aligned : v.toNat % 8 = 0)
    (read : wordAt (bytes a s) v = data) : WordGrant env v data := by
  have fit : v.toNat+8 ≤ 2^64 := hit.elim (subvalid e.geometry.state) (subvalid e.geometry.event)
  have allow : canRead a.b v 8 := ⟨.inr (.inr rfl),aligned,
    hit.elim (fun x => .inr (.inl x)) (fun x => .inl x)⟩
  obtain ⟨tr,rd,unmasked,_⟩ := e.reads s c.frame.1.platform _ _ allow
  constructor
  · rw [f.scope]; exact .inr ⟨rfl,rfl,hit⟩
  · rw [f.map,f.entry]
    exact ⟨a.physical v,tr,rd⟩
  · rw [f.entry]; exact unmasked
  · exact aligned
  · rw [f.map,mappedWord fit rfl,read]

theorem LookupEnv.field (e : Loaded load a) (c : Looking a s) (f : LookupEnv a s env)
    (field : Field a.b (bytes a s) v data) : WordGrant env v data :=
  f.wordGrant e c (.inl field.insideState) field.aligned field.read

theorem Looking.resumeAligned (e : Loaded load a) :
    Sail.BitVec.access (a.b.lookupRet .linuxRV) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  have align := e.alignment
  rw [← e.entry] at align
  unfold buffers at align
  rw [lookup_offset a]
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

end Quic.PeerStream.RISCV64
