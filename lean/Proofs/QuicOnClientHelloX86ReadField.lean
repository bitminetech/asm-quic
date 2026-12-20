import Proofs.QuicOnClientHelloX86Reload

namespace Quic.OnClientHello.X86_64
open X86
open Quic.Baseline Quic.OnClientHello.Registered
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

open Quic.TPRead (Wire)

def fieldLog (k : Field) (p : Profile) (b : Buffers) (cur : Address) (α : Type) :
    List (Observation (Sum (List Quic.Rd16.TraceEvent) α)) :=
  decodeLog k p b cur α ++ (reloadLog k p b).map Observation.step

theorem readField (k : Field) (e : Loaded l a) (z : DecoderImage a) (rest : Children Cpu)
    {cur : Address} {hi lo : UInt8} {xs : Wire}
    (f : Framed a s) (live : s.ms = none) (sp : s.regs.rsp = a.b.fp os.profile)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (wordOffset k))
    (start : s.regs.rdi = cur) (stop : s.regs.rsi = a.b.stop)
    (df : s.flags.df = false)
    (input : Span a.b (bytes s.mem) cur (hi::lo::xs))
    {n : Nat} (value : Rd16.reference 2 hi lo = some n) :
    ∃ t, Route engine os.profile a.b (decodedChildren a rest)
      (fieldLog k os.profile a.b cur rest.Log) s t ∧ Reloaded a k s t cur n := by
  obtain ⟨u,pre,back⟩ := decodeWord k e z rest f live sp pc start stop df input value
  obtain ⟨t,post,done⟩ := back.reload e (decodedChildren a rest)
  exact ⟨t,pre.append post,done⟩

theorem keptBank {m t : Bytes} (change : DecoderChange os.profile a.b m t)
    (h : Saved os.profile a.b m (saved a.initial)) :
    Saved os.profile a.b t (saved a.initial) := by
  constructor
  intro i v mem
  have fit : i + 8 ≤ frame os.profile ∧ (i + 8 ≤ decoderOffset os.profile ∨ decoderEnd os.profile ≤ i) := by
    simp only [saved,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;>
      cases os <;> decide
  rw [change.word i fit.1 fit.2,h.value i v mem]

theorem Reloaded.exit {origin : Cpu} {cur : Address} {n prev : Nat} {k : Field}
    (h : Reloaded a k origin s cur n) (start : ExitAt a origin prev) :
    ExitAt a s (wordOffset k + 80) := by
  exact ⟨h.frame,h.live,h.pc,h.sp,h.ambient.trans start.ambient,
    keptBank h.reply.changed start.bank⟩

end Quic.OnClientHello.X86_64
