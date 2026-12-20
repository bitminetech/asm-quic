import Proofs.QuicOnClientHelloX86StagePair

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

theorem prepareWord (k : Field) (e : Loaded l a) (c : Children Cpu)
    {cur : Address} {hi lo : UInt8} {xs : Wire}
    (f : Framed a s) (live : s.ms = none) (sp : s.regs.rsp = a.b.fp os.profile)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (wordOffset k))
    (start : s.regs.rdi = cur) (stop : s.regs.rsi = a.b.stop)
    (input : Span a.b (bytes s.mem) cur (hi::lo::xs)) :
    ∃ t, Route engine os.profile a.b c ((prepareLog k os.profile a.b cur).map Observation.step) s t ∧
      Framed a t ∧ t.ms = none ∧ t.rip = a.b.entry + BitVec.ofNat 64 (wordOffset k + 47) ∧
      Prepared os.profile a.b (bytes s.mem) (bytes t.mem) cur hi lo ∧
      t.regs.rsp = a.b.fp os.profile ∧
      t.regs.rdi = slot os.profile a.b 0 ∧ t.regs.rsi = slot os.profile a.b 8 ∧
      t.regs.rdx = slot os.profile a.b 16 ∧
      (∀ i : GPR, i ≠ .rax → i ≠ .rdi → i ≠ .rsi → i ≠ .rdx → t.regs.get i = s.regs.get i) ∧
      Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient s := by
  obtain ⟨u0,run,f0,live0,p0,done,kept,amb⟩ :=
    stagePair k e c f live sp pc start stop input
  have sp0 : u0.regs.rsp = a.b.fp os.profile := (kept .rsp (by decide)).trans sp
  let u1 := prep32 u0
  have r0 := at_prep32 k (s := u0) e f0 live0 p0
  have p1 : u1.rip = a.b.entry + BitVec.ofNat 64 (wordOffset k + 37) := by
    change u0.rip + 5 = _
    rw [p0];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  let u2 := prep37 u1
  have r1 := at_prep37 k (s := u1) e f0 live0 p1
  have p2 : u2.rip = a.b.entry + BitVec.ofNat 64 (wordOffset k + 42) := by
    change u1.rip + 5 = _
    rw [p1];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  let u3 := prep42 u2
  have r2 := at_prep42 k (s := u2) e f0 live0 p2
  have p3 : u3.rip = a.b.entry + BitVec.ofNat 64 (wordOffset k + 47) := by
    change u2.rip + 5 = _
    rw [p2];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b ((prepareLog k os.profile a.b cur).drop 7) u0 u3 := by
    have steps := r0.append (r1.append r2)
    simpa [observe,prepareLog,p0,p1,p2] using steps
  have scope : Scoped os.profile a.b ((prepareLog k os.profile a.b cur).drop 7) :=
    fun ev he => prepareScope k e input.pair.1.1 input.pair.2.1 ev (List.mem_of_mem_drop he)
  have all := run.append (.block path scope)
  rw [← List.map_append,List.take_append_drop] at all
  refine ⟨u3,all,f0,live0,p3,done,sp0,?_,?_,?_,?_,amb⟩
  · change u0.regs.rsp+32 = _
    rw [sp0]; cases os <;> simp [slot,cell,decoderOffset,Quic.HeapAlloc.X86_64.OS.profile]
  · change u0.regs.rsp+40 = _
    rw [sp0]; cases os <;> simp [slot,cell,decoderOffset,Quic.HeapAlloc.X86_64.OS.profile]
  · change u0.regs.rsp+48 = _
    rw [sp0]; cases os <;> simp [slot,cell,decoderOffset,Quic.HeapAlloc.X86_64.OS.profile]
  · intro i a0 a1 a2 a3
    rw [← kept i a0]
    cases i <;> first | rfl | contradiction

end Quic.OnClientHello.X86_64
