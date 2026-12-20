import Proofs.QuicFramesOutRISCV64SpaceBack

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
variable {k : Later}

def spaceRoute (α : Type) (b : Buffers) (k : Later) :
    List (Observation (Sum SpaceLog α)) :=
  ((spacePrep b .linuxRV k).map Observation.step ++
    [Observation.step (callEvent b k.call)]) ++
      [.nested .space (.inl (pnTrace b k))]

theorem prepScope (e : Loaded l a) (k : Later) : Scoped .linuxRV a.b (spacePrep a.b .linuxRV k) := by
  cases k
  · exact space2SetupScope e
  · exact space1SetupScope e

theorem Emitted.keys {i : Nat} (h : Emitted l a s i) (e : Loaded l a) (k : Later) :
    mappedBytes (mapping a s) (a.b.connection + k.offset) 8 = (k.keys a.b).toBitVec := by
  have hit : inside a.b.state (a.b.connection + k.offset) 8 := by
    cases k
    · exact e.geometry.connectionRead (i := 1336) (by decide)
    · exact e.geometry.connectionRead (i := 840) (by decide)
  have fit := subvalid e.geometry.state hit
  have orig : mappedBytes (mapping a a.initial) (a.b.connection + k.offset) 8 = (k.keys a.b).toBitVec := by
    cases k
    · exact e.fields.app
    · exact e.fields.hs
  exact (mappedWord fit rfl).trans ((h.word e hit).trans ((mappedWord fit rfl).symm.trans orig))

theorem throughSpace (e : Loaded l a) (z : SpaceImage a) (rest : Children RAMMachine)
    (h : Emitted l a s (spaceBegin k)) :
    ∃ t, Route engine .linuxRV a.b (spaceChildren a rest) (spaceRoute rest.Log a.b k) s t ∧
      Emitted l a t (callOffset k.call + 4) ∧
      mappedBytes (mapping a t) (cell .linuxRV a.b 216) 8 = k.offset := by
  obtain ⟨go,room,m,bank,wrote⟩ := h
  obtain ⟨u,prep,act,before,arg,out⟩ := prepareSpace e go bank
  obtain ⟨edge,child⟩ := enterSpace e z act before arg out
  obtain ⟨t,call,ev⟩ := child.run e z rest
  obtain ⟨step,after⟩ := spaceBack act e child ev
  refine ⟨t,.append (.append (.block prep (prepScope e k))
    (.block edge (callScope e k.call))) call,⟨step,room,m,after.drop,wrote⟩,?_⟩
  have fit := after.cellValid e.geometry List.mem_cons_self
  exact (mappedWord fit rfl).trans (after.value _ _ List.mem_cons_self)

end Quic.FramesOut.RISCV64
