import Proofs.QuicOnClientHelloARM64OctetStage

namespace Quic.OnClientHello.ARM64.Octet
open Quic.Baseline Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.TPRead (Wire)

theorem prepareByte (k : ByteField) (e : Loaded l a) (c : Children Arm64.State)
    {cur : Address} {hi : UInt8} {xs : Wire}
    (f : Framed a s) (live : s.status = .Running) (sp : s.sp = a.b.fp os.profile)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (wordOffset k))
    (start : reg s 0 = cur)
    (input : Span a.b (bytes s.mem) cur (hi::xs)) :
    ∃ t, Route engine os.profile a.b c ((prepareLog k os.profile a.b cur).map Observation.step) s t ∧
      Framed a t ∧ t.status = .Running ∧ t.pc = a.b.entry + BitVec.ofNat 64 (wordOffset k + 32) ∧
      BytePrep os.profile a.b (bytes s.mem) (bytes t.mem) cur hi ∧
      t.sp = a.b.fp os.profile ∧
      reg t 0 = slot os.profile a.b 0 ∧ reg t 1 = slot os.profile a.b 8 ∧
      reg t 2 = slot os.profile a.b 16 ∧ t.vregs = s.vregs ∧
      (∀ i : BitVec 5, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 9 → t.regs.read i = s.regs.read i) := by
  obtain ⟨u0,run,f0,live0,p0,done,stk,amb,kept⟩ :=
    stageByte k e c f live sp pc start input
  have sp0 : u0.sp = a.b.fp os.profile := stk.trans sp
  let u1 := prep20 u0
  have r0 := at_prep20 k (s := u0) e f0 live0 p0
  have p1 : u1.pc = a.b.entry + BitVec.ofNat 64 (wordOffset k + 24) := by
    change u0.pc + 4 = _
    rw [p0];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  let u2 := prep24 u1
  have r1 := at_prep24 k (s := u1) e f0 live0 p1
  have p2 : u2.pc = a.b.entry + BitVec.ofNat 64 (wordOffset k + 28) := by
    change u1.pc + 4 = _
    rw [p1];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  let u3 := prep28 u2
  have r2 := at_prep28 k (s := u2) e f0 live0 p2
  have p3 : u3.pc = a.b.entry + BitVec.ofNat 64 (wordOffset k + 32) := by
    change u2.pc + 4 = _
    rw [p2];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b ((prepareLog k os.profile a.b cur).drop 5) u0 u3 := by
    have steps := r0.append (r1.append r2)
    cases k <;> exact steps
  have scope : Scoped os.profile a.b ((prepareLog k os.profile a.b cur).drop 5) :=
    fun ev he => prepareScope k e (by simpa using (input.location (i := 0) (by simp)).2.1) ev (List.mem_of_mem_drop he)
  have all := run.append (.block path scope)
  rw [← List.map_append,List.take_append_drop] at all
  refine ⟨u3,all,f0,live0,p3,done,sp0,?_,?_,?_,amb,?_⟩
  · change u0.sp = _
    rw [sp0]; cases os <;> simp [slot,cell,decoderOffset,Quic.HeapAlloc.ARM64.OS.profile]
  · change u0.sp+8 = _
    rw [sp0]; cases os <;> simp [slot,cell,decoderOffset,Quic.HeapAlloc.ARM64.OS.profile]
  · change u0.sp+16 = _
    rw [sp0]; cases os <;> simp [slot,cell,decoderOffset,Quic.HeapAlloc.ARM64.OS.profile]
  · intro i a0 a1 a2 a3
    rw [← kept i a3]
    simp only [u3,u2,u1,prep28,prep24,prep20,Arm64.RegFile.read,Arm64.RegFile.write,
      if_neg a0,if_neg a1,if_neg a2]

end Quic.OnClientHello.ARM64.Octet
