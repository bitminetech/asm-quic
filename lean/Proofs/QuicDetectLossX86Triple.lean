import Proofs.QuicDetectLossFinalEffect
import Proofs.QuicCCLostX86_64Baseline
import Expected.QuicDetectLossX86CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86CCAdmission
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


variable {d : Children l} {off : Nat}

theorem threeWrites (e : Loaded l a) {v1 v2 v3 : Address} {i j k : Nat}
    (f1 : Field (buffers a) v1 i) (f2 : Field (buffers a) v2 j) (f3 : Field (buffers a) v3 k)
    (w1 w2 w3 : Address)
    (mem : t.mem = (((s.mem.writeSize .q v1 w1).writeSize .q v2 w2).writeSize .q v3 w3)) :
    MemoryFrame (buffers a).ram.Contains s.mem t.mem ∧
    View (buffers a) (arena a t) (triple (arena a s) i j k w1 w2 w3) := by
  let u : Cpu := {s with mem := s.mem.writeSize .q v1 w1}
  let v : Cpu := {u with mem := u.mem.writeSize .q v2 w2}
  have w1eq : u.mem = s.mem.writeSize .q v1 w1 := rfl
  have fr1 : MemoryFrame (buffers a).ram.Contains s.mem u.mem := by
    rw [w1eq]
    exact MemoryFrame.word _ _ _ fun _ hi => offset_in e.geometry.stateValid (f1.area e.geometry) hi
  have h1 := word_effect (s := s) (t := u) (orig := arena a s) (fun _ _ => rfl) e f1 w1 w1eq
  have w2eq : v.mem = u.mem.writeSize .q v2 w2 := rfl
  have fr2 : MemoryFrame (buffers a).ram.Contains u.mem v.mem := by
    rw [w2eq]
    exact MemoryFrame.word _ _ _ fun _ hi => offset_in e.geometry.stateValid (f2.area e.geometry) hi
  have h2 := word_effect (s := u) (t := v) h1 e f2 w2 w2eq
  have w3eq : t.mem = v.mem.writeSize .q v3 w3 := mem
  have fr3 : MemoryFrame (buffers a).ram.Contains v.mem t.mem := by
    rw [w3eq]
    exact MemoryFrame.word _ _ _ fun _ hi => offset_in e.geometry.stateValid (f3.area e.geometry) hi
  have h3 := word_effect (s := v) (t := t) h2 e f3 w3 w3eq
  exact ⟨fr1.trans (fr2.trans fr3),h3⟩

end Quic.DetectLoss.Machine.X86_64
