import Proofs.QuicFramesOutX86SpaceBack

namespace Quic.FramesOut.X86_64
open X86
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
variable {k : Later}

def spaceRoute (α : Type) (p : Profile) (b : Buffers) (k : Later) :
    List (Observation (Sum SpaceLog α)) :=
  ((spacePrep b p k).map Observation.step ++
    [Observation.step (callEvent p b k.call)]) ++
      [.nested .space (.inl (pnTrace p b k))]

theorem prepScope (e : Loaded l a) (k : Later) : Scoped os.profile a.b (spacePrep a.b os.profile k) := by
  cases k
  · exact space2SetupScope e
  · exact space1SetupScope e

theorem Emitted.keys {i : Nat} (h : Emitted a s i) (e : Loaded l a) (k : Later) :
    s.mem.readSize .q (a.b.connection + k.offset) = (k.keys a.b).toBitVec := by
  have hit : inside a.b.state (a.b.connection + k.offset) 8 := by
    cases k
    · exact e.geometry.connectionRead (i := 1336) (by decide)
    · exact e.geometry.connectionRead (i := 840) (by decide)
  have fit := subvalid e.geometry.state hit
  have orig : a.initial.mem.readSize .q (a.b.connection + k.offset) = (k.keys a.b).toBitVec := by
    cases k
    · exact e.fields.app
    · exact e.fields.hs
  exact (Quic.TPWrite.X86_64.read_word _ _ fit).trans ((h.word e hit).trans ((Quic.TPWrite.X86_64.read_word _ _ fit).symm.trans orig))

theorem throughSpace (e : Loaded l a) (z : SpaceImage a) (rest : Children Cpu)
    (h : Emitted a s (spaceBegin k)) :
    ∃ t, Route engine os.profile a.b (spaceChildren a rest) (spaceRoute rest.Log os.profile a.b k) s t ∧
      Emitted a t (callOffset k.call + 5) ∧
      t.mem.readSize .q (cell os.profile a.b 136) = k.offset := by
  obtain ⟨go,room,m,bank,wrote⟩ := h
  obtain ⟨u,prep,act,before,arg,out⟩ := prepareSpace e go bank
  obtain ⟨edge,child⟩ := enterSpace e z act before arg out
  obtain ⟨t,call,ev⟩ := child.run e z rest
  obtain ⟨step,after⟩ := spaceBack act e child ev
  refine ⟨t,.append (.append (.block prep (prepScope e k))
    (.block edge (callScope e k.call))) call,⟨step,room,m,after.drop,wrote⟩,?_⟩
  have fit := after.cellValid e.geometry List.mem_cons_self
  exact (Quic.TPWrite.X86_64.read_word _ _ fit).trans (after.value _ _ List.mem_cons_self)

end Quic.FramesOut.X86_64
