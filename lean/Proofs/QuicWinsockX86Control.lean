import Proofs.QuicWinsockX86Restore

namespace Quic.Winsock.X86_64
open Quic.Baseline
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.Put24.Contract (Load)
open X86

set_option maxRecDepth 32000
set_option maxHeartbeats 4500000

variable {l : Load .windowsX86} {k : Service} {p : Key} {s t u : Cpu} {es : List Event}

def resetEntry (s : Cpu) : Cpu :=
  reset13 (reset12 (reset11 (reset10 (reset9 (reset8 (reset7 (reset6 (reset5 (reset4 (reset3 (reset2 (reset1 (reset0 s)))))))))))))


open Quic.DerIntGet.X86_64 (readWordWrite)

theorem clearFrame {A : Address → Prop} (m : Mem) (a : Address)
    (grant : ∀ i < 4, A (a + BitVec.ofNat 64 i)) : MemoryFrame A m (m.writeSize .d a 0) :=
  fun q no => Quic.HeapAlloc.X86_64.writeN_other m a q 0 4
    (fun i h eq => no (eq ▸ grant i h))

theorem away (m : Mem) (a b x : Val) (sz : Size)
    (apart : ∀ i < sz.bytes, ∀ j < 8, b + BitVec.ofNat 64 i ≠ a + BitVec.ofNat 64 j) :
    (m.writeSize .q a x).readSize sz b = m.readSize sz b := by
  have fr := MemoryFrame.word (allowed := fun v => ∃ i < 8, v = a + BitVec.ofNat 64 i)
    m a x (fun i h => ⟨i,h,rfl⟩)
  exact MemoryFrame.readN fr b _ (fun i hi ⟨j,hj,eq⟩ => apart i hi j hj eq)

theorem zero32 (m : Mem) (a : Address) : (m.writeSize .d a 0).readSize .d a = 0 := by
  simp [Mem.writeSize,Mem.readSize,Mem.writeN,Mem.readN,Size.bytes,Mem.read,Mem.write,BitVec.add_assoc]

def stackData (m : Mem) (f link : Val) : Mem :=
  let m := m.writeSize .d (f+72) 0
  let m := (m.writeSize .q (f+32) 0).writeSize .q (f+40) 0
  let m := (m.writeSize .q (f+48) (f+76)).writeSize .q (f+56) 0
  (m.writeSize .q (f+64) 0).writeSize .q (f-8) link

theorem stackReads (m : Mem) (f link : Val) :
    (stackData m f link).readSize .q (f+32) = 0 ∧
    (stackData m f link).readSize .q (f+40) = 0 ∧
    (stackData m f link).readSize .q (f+48) = f+76 ∧
    (stackData m f link).readSize .q (f+56) = 0 ∧
    (stackData m f link).readSize .q (f+64) = 0 ∧
    (stackData m f link).readSize .d (f+72) = 0 := by
  unfold stackData
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [away,away,away,away,away,readWordWrite]
    all_goals intro i hi k hk;change i < 8 at hi;bv_omega
  · rw [away,away,away,away,readWordWrite]
    all_goals intro i hi k hk;change i < 8 at hi;bv_omega
  · rw [away,away,away,readWordWrite]
    all_goals intro i hi k hk;change i < 8 at hi;bv_omega
  · rw [away,away,readWordWrite]
    all_goals intro i hi k hk;change i < 8 at hi;bv_omega
  · rw [away,readWordWrite]
    all_goals intro i hi k hk;change i < 8 at hi;bv_omega
  · rw [away,away,away,away,away,away,zero32]
    all_goals intro i hi k hk;change i < 4 at hi;bv_omega

theorem resetData (e : Loaded .reset l p s) :
    (resetEntry s).mem = stackData s.mem (p.frame .x86 .reset) (plus p.entry 82) := by
  have link : s.rip+4+8+3+5+5+6+9+9+5+5+9+9+5 = plus p.entry 82 := by
    rw [e.pc];unfold plus;bv_omega
  rw [← link]
  change _ = stackData s.mem (p.sp-88) _
  rw [← e.sp];rfl

theorem resetMemory (e : Loaded .reset l p s) : Frame .reset p s.mem (resetEntry s).mem := by
  rw [resetData e]
  have g := e.geometry
  refine MemoryFrame.trans (clearFrame _ _ fun _ h => .inl (offset_in g.stackValid
    (g.room 72 4 (by decide) (by decide)) h)) ?_
  refine MemoryFrame.trans (MemoryFrame.word _ _ 0 fun _ h => .inl (offset_in g.stackValid
    (g.room 32 8 (by decide) (by decide)) h)) ?_
  refine MemoryFrame.trans (MemoryFrame.word _ _ 0 fun _ h => .inl (offset_in g.stackValid
    (g.room 40 8 (by decide) (by decide)) h)) ?_
  refine MemoryFrame.trans (MemoryFrame.word _ _ (p.frame .x86 .reset+76) fun _ h => .inl (offset_in g.stackValid
    (g.room 48 8 (by decide) (by decide)) h)) ?_
  refine MemoryFrame.trans (MemoryFrame.word _ _ 0 fun _ h => .inl (offset_in g.stackValid
    (g.room 56 8 (by decide) (by decide)) h)) ?_
  refine MemoryFrame.trans (MemoryFrame.word _ _ 0 fun _ h => .inl (offset_in g.stackValid
    (g.room 64 8 (by decide) (by decide)) h)) ?_
  exact MemoryFrame.word _ _ _ fun _ h => .inl (offset_in g.stackValid g.callSlot h)

end Quic.Winsock.X86_64
