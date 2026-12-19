import Proofs.QuicTPReadX86Back
import Proofs.QuicTPReadCharge

namespace Quic.TPRead.X86_64
open X86
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.Vget (relativeAddress)
open Quic.TPWrite.X86_64 (byteRead)
variable {t : Cpu}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

def windowLog (α : Type) (k : ReadKind) (p : Profile) (b : Buffers) (cur : Address) (wire : Wire) :
    List (Observation (Sum (List Quic.Vget.TraceEvent) α)) :=
  (enterLog k p b cur wire).map Observation.step ++ [.nested .varint (.inl (varintLog p b wire))]

theorem windowLog_public (α : Type) (k : ReadKind) (p : Profile) (b : Buffers) (cur : Address) (x y : Wire)
    (span : x.length = y.length) (head : Quic.TPRead.width x = Quic.TPRead.width y) :
    windowLog α k p b cur x = windowLog α k p b cur y := by
  rw [windowLog,windowLog,enterLog_public k p b cur x y span,varintLog_public p b x y span head]

theorem windowCost {α : Type} (charge : α → Nat) (k : ReadKind) (p : Profile) (b : Buffers)
    (cur : Address) (wire : Wire) (budget : (varintLog p b wire).length ≤ 67) :
    cost (decoderCharge charge) (windowLog α k p b cur wire) ≤ 128 := by
  have size : (window wire).length ≤ 8 := by rw [copy_size];omega
  have per : ∀ i, (byteLog k p b cur i).length = 5 := fun _ => rfl
  rw [windowLog,costDecoder,enterLog,stageLog]
  simp only [List.length_append,copyLog_length _ per]
  have one : (testLog k b).length = 2 := rfl
  have two : (capLog k p b).length ≤ 9 := by
    exact Nat.le_refl _
  have three : (passLog k b).length = 3 := rfl
  have four : (invokeLog k p b).length = 1 := rfl
  omega

theorem decodeWindow (k : ReadKind) (e : Loaded l a) (z : DecoderGrant a)
    (rest : Children Cpu)
    (seg : Segment a.b (bytes s.mem) cur last wire) (ne : wire ≠ [])
    (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (readOffset k))
    (sp : s.regs.rsp = a.b.fp os.profile) (src : s.regs.rdi = cur) (bound : s.regs.rsi = last)
    (df : s.flags.df = false) :
    ∃ t, Route engine os.profile a.b (decodedChildren a rest)
        (windowLog rest.Log k os.profile a.b cur wire) s t ∧
      Back a k s t cur last wire ∧
      ∀ charge : rest.Log → Nat, cost (decoderCharge charge)
        (windowLog rest.Log k os.profile a.b cur wire) ≤ 128 := by
  have dest : canonical (a.b.child .varint) = true := by
    simpa [relativeAddress] using z.canonicalCode 0 (by decide)
  obtain ⟨u,setupPath,h⟩ := enter k e (decodedChildren a rest) seg ne f live pc sp src bound dest
  obtain ⟨t,path,budget,_,ret,mem⟩ := h.execute e z rest df
  exact ⟨t,setupPath.append path,h.back e ret mem,fun charge => windowCost charge k os.profile a.b cur wire budget⟩

end Quic.TPRead.X86_64
