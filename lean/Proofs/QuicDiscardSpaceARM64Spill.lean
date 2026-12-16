import Proofs.QuicDiscardSpaceARM64Bytes
import Proofs.QuicDiscardSpaceGeometry

namespace Quic.DiscardSpace.Machine.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}


structure Spills (p : Buffers) (s : State) (m : Memory) : Prop where
  saved29 : m.read64 (slot p 0) = (reg s 29)
  saved30 : m.read64 (slot p 8) = (reg s 30)
  saved19 : m.read64 (slot p 16) = (reg s 19)
  saved20 : m.read64 (slot p 24) = (reg s 20)
  saved21 : m.read64 (slot p 32) = (reg s 21)
  saved22 : m.read64 (slot p 40) = (reg s 22)
  saved23 : m.read64 (slot p 48) = (reg s 23)
  saved24 : m.read64 (slot p 56) = (reg s 24)
  saved25 : m.read64 (slot p 64) = (reg s 25)
  saved26 : m.read64 (slot p 72) = (reg s 26)
  saved27 : m.read64 (slot p 80) = (reg s 27)
  saved28 : m.read64 (slot p 88) = (reg s 28)

def save (p : Buffers) (s : State) (m : Memory) :=
  let m1 := m.write64 (slot p 0) (reg s 29)
  let m2 := m1.write64 (slot p 8) (reg s 30)
  let m3 := m2.write64 (slot p 16) (reg s 19)
  let m4 := m3.write64 (slot p 24) (reg s 20)
  let m5 := m4.write64 (slot p 32) (reg s 21)
  let m6 := m5.write64 (slot p 40) (reg s 22)
  let m7 := m6.write64 (slot p 48) (reg s 23)
  let m8 := m7.write64 (slot p 56) (reg s 24)
  let m9 := m8.write64 (slot p 64) (reg s 25)
  let m10 := m9.write64 (slot p 72) (reg s 26)
  let m11 := m10.write64 (slot p 80) (reg s 27)
  let m12 := m11.write64 (slot p 88) (reg s 28)
  m12

theorem saved (g : Geometry os.profile p) (s : State) (m : Memory) :
    Spills p s (save p s m) ∧
    MemoryFrame (p.stackWrite os.profile).Contains m (save p s m) := by
  let m1 := m.write64 (slot p 0) (reg s 29)
  let m2 := m1.write64 (slot p 8) (reg s 30)
  let m3 := m2.write64 (slot p 16) (reg s 19)
  let m4 := m3.write64 (slot p 24) (reg s 20)
  let m5 := m4.write64 (slot p 32) (reg s 21)
  let m6 := m5.write64 (slot p 40) (reg s 22)
  let m7 := m6.write64 (slot p 48) (reg s 23)
  let m8 := m7.write64 (slot p 56) (reg s 24)
  let m9 := m8.write64 (slot p 64) (reg s 25)
  let m10 := m9.write64 (slot p 72) (reg s 26)
  let m11 := m10.write64 (slot p 80) (reg s 27)
  let m12 := m11.write64 (slot p 88) (reg s 28)
  constructor
  · constructor
    · exact (stack_keep g m11 0 88 (by decide) (by decide) (by decide) (reg s 28)).trans
        ((stack_keep g m10 0 80 (by decide) (by decide) (by decide) (reg s 27)).trans
        ((stack_keep g m9 0 72 (by decide) (by decide) (by decide) (reg s 26)).trans
        ((stack_keep g m8 0 64 (by decide) (by decide) (by decide) (reg s 25)).trans
        ((stack_keep g m7 0 56 (by decide) (by decide) (by decide) (reg s 24)).trans
        ((stack_keep g m6 0 48 (by decide) (by decide) (by decide) (reg s 23)).trans
        ((stack_keep g m5 0 40 (by decide) (by decide) (by decide) (reg s 22)).trans
        ((stack_keep g m4 0 32 (by decide) (by decide) (by decide) (reg s 21)).trans
        ((stack_keep g m3 0 24 (by decide) (by decide) (by decide) (reg s 20)).trans
        ((stack_keep g m2 0 16 (by decide) (by decide) (by decide) (reg s 19)).trans
        ((stack_keep g m1 0 8 (by decide) (by decide) (by decide) (reg s 30)).trans
        (stack_written g m 0 (by decide) (reg s 29))))))))))))
    · exact (stack_keep g m11 8 88 (by decide) (by decide) (by decide) (reg s 28)).trans
        ((stack_keep g m10 8 80 (by decide) (by decide) (by decide) (reg s 27)).trans
        ((stack_keep g m9 8 72 (by decide) (by decide) (by decide) (reg s 26)).trans
        ((stack_keep g m8 8 64 (by decide) (by decide) (by decide) (reg s 25)).trans
        ((stack_keep g m7 8 56 (by decide) (by decide) (by decide) (reg s 24)).trans
        ((stack_keep g m6 8 48 (by decide) (by decide) (by decide) (reg s 23)).trans
        ((stack_keep g m5 8 40 (by decide) (by decide) (by decide) (reg s 22)).trans
        ((stack_keep g m4 8 32 (by decide) (by decide) (by decide) (reg s 21)).trans
        ((stack_keep g m3 8 24 (by decide) (by decide) (by decide) (reg s 20)).trans
        ((stack_keep g m2 8 16 (by decide) (by decide) (by decide) (reg s 19)).trans
        (stack_written g m1 8 (by decide) (reg s 30)))))))))))
    · exact (stack_keep g m11 16 88 (by decide) (by decide) (by decide) (reg s 28)).trans
        ((stack_keep g m10 16 80 (by decide) (by decide) (by decide) (reg s 27)).trans
        ((stack_keep g m9 16 72 (by decide) (by decide) (by decide) (reg s 26)).trans
        ((stack_keep g m8 16 64 (by decide) (by decide) (by decide) (reg s 25)).trans
        ((stack_keep g m7 16 56 (by decide) (by decide) (by decide) (reg s 24)).trans
        ((stack_keep g m6 16 48 (by decide) (by decide) (by decide) (reg s 23)).trans
        ((stack_keep g m5 16 40 (by decide) (by decide) (by decide) (reg s 22)).trans
        ((stack_keep g m4 16 32 (by decide) (by decide) (by decide) (reg s 21)).trans
        ((stack_keep g m3 16 24 (by decide) (by decide) (by decide) (reg s 20)).trans
        (stack_written g m2 16 (by decide) (reg s 19))))))))))
    · exact (stack_keep g m11 24 88 (by decide) (by decide) (by decide) (reg s 28)).trans
        ((stack_keep g m10 24 80 (by decide) (by decide) (by decide) (reg s 27)).trans
        ((stack_keep g m9 24 72 (by decide) (by decide) (by decide) (reg s 26)).trans
        ((stack_keep g m8 24 64 (by decide) (by decide) (by decide) (reg s 25)).trans
        ((stack_keep g m7 24 56 (by decide) (by decide) (by decide) (reg s 24)).trans
        ((stack_keep g m6 24 48 (by decide) (by decide) (by decide) (reg s 23)).trans
        ((stack_keep g m5 24 40 (by decide) (by decide) (by decide) (reg s 22)).trans
        ((stack_keep g m4 24 32 (by decide) (by decide) (by decide) (reg s 21)).trans
        (stack_written g m3 24 (by decide) (reg s 20)))))))))
    · exact (stack_keep g m11 32 88 (by decide) (by decide) (by decide) (reg s 28)).trans
        ((stack_keep g m10 32 80 (by decide) (by decide) (by decide) (reg s 27)).trans
        ((stack_keep g m9 32 72 (by decide) (by decide) (by decide) (reg s 26)).trans
        ((stack_keep g m8 32 64 (by decide) (by decide) (by decide) (reg s 25)).trans
        ((stack_keep g m7 32 56 (by decide) (by decide) (by decide) (reg s 24)).trans
        ((stack_keep g m6 32 48 (by decide) (by decide) (by decide) (reg s 23)).trans
        ((stack_keep g m5 32 40 (by decide) (by decide) (by decide) (reg s 22)).trans
        (stack_written g m4 32 (by decide) (reg s 21))))))))
    · exact (stack_keep g m11 40 88 (by decide) (by decide) (by decide) (reg s 28)).trans
        ((stack_keep g m10 40 80 (by decide) (by decide) (by decide) (reg s 27)).trans
        ((stack_keep g m9 40 72 (by decide) (by decide) (by decide) (reg s 26)).trans
        ((stack_keep g m8 40 64 (by decide) (by decide) (by decide) (reg s 25)).trans
        ((stack_keep g m7 40 56 (by decide) (by decide) (by decide) (reg s 24)).trans
        ((stack_keep g m6 40 48 (by decide) (by decide) (by decide) (reg s 23)).trans
        (stack_written g m5 40 (by decide) (reg s 22)))))))
    · exact (stack_keep g m11 48 88 (by decide) (by decide) (by decide) (reg s 28)).trans
        ((stack_keep g m10 48 80 (by decide) (by decide) (by decide) (reg s 27)).trans
        ((stack_keep g m9 48 72 (by decide) (by decide) (by decide) (reg s 26)).trans
        ((stack_keep g m8 48 64 (by decide) (by decide) (by decide) (reg s 25)).trans
        ((stack_keep g m7 48 56 (by decide) (by decide) (by decide) (reg s 24)).trans
        (stack_written g m6 48 (by decide) (reg s 23))))))
    · exact (stack_keep g m11 56 88 (by decide) (by decide) (by decide) (reg s 28)).trans
        ((stack_keep g m10 56 80 (by decide) (by decide) (by decide) (reg s 27)).trans
        ((stack_keep g m9 56 72 (by decide) (by decide) (by decide) (reg s 26)).trans
        ((stack_keep g m8 56 64 (by decide) (by decide) (by decide) (reg s 25)).trans
        (stack_written g m7 56 (by decide) (reg s 24)))))
    · exact (stack_keep g m11 64 88 (by decide) (by decide) (by decide) (reg s 28)).trans
        ((stack_keep g m10 64 80 (by decide) (by decide) (by decide) (reg s 27)).trans
        ((stack_keep g m9 64 72 (by decide) (by decide) (by decide) (reg s 26)).trans
        (stack_written g m8 64 (by decide) (reg s 25))))
    · exact (stack_keep g m11 72 88 (by decide) (by decide) (by decide) (reg s 28)).trans
        ((stack_keep g m10 72 80 (by decide) (by decide) (by decide) (reg s 27)).trans
        (stack_written g m9 72 (by decide) (reg s 26)))
    · exact (stack_keep g m11 80 88 (by decide) (by decide) (by decide) (reg s 28)).trans
        (stack_written g m10 80 (by decide) (reg s 27))
    · exact stack_written g m11 88 (by decide) (reg s 28)
  · exact (stack_word g 0 (by decide) m (reg s 29)).trans
      ((stack_word g 8 (by decide) m1 (reg s 30)).trans
      ((stack_word g 16 (by decide) m2 (reg s 19)).trans
      ((stack_word g 24 (by decide) m3 (reg s 20)).trans
      ((stack_word g 32 (by decide) m4 (reg s 21)).trans
      ((stack_word g 40 (by decide) m5 (reg s 22)).trans
      ((stack_word g 48 (by decide) m6 (reg s 23)).trans
      ((stack_word g 56 (by decide) m7 (reg s 24)).trans
      ((stack_word g 64 (by decide) m8 (reg s 25)).trans
      ((stack_word g 72 (by decide) m9 (reg s 26)).trans
      ((stack_word g 80 (by decide) m10 (reg s 27)).trans
      (stack_word g 88 (by decide) m11 (reg s 28))))))))))))

end Quic.DiscardSpace.Machine.ARM64
