import Expected.QuicShellNowARM64
import Proofs.QuicShellNowGeometry
import Proofs.QuicStreamAdvanceARM64Memory
import Proofs.QuicStreamCreditARM64Memory

namespace Quic.ShellNow.ARM64
open Quic.Baseline
open Quic.Winsock (plus reads)
open Quic.Winsock.ARM64 (observe words Executable)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.Put24.Contract (Load)
open Arm64

set_option maxRecDepth 32000
set_option maxHeartbeats 650000

variable {l : Load .windowsArm} {p : Key} {s t u : State} {es : List Event}

abbrev Frame (p : Key) := MemoryFrame (p.changes .arm)

theorem Loaded.slotValue (q : Query) (e : Loaded l p s) (f : Frame p s.mem t.mem) :
    t.mem.read64 (p.slot q) = p.api q := by
  refine (MemoryFrame.read64 f _ ?_).trans (e.binding q)
  intro i hi
  exact e.geometry.protectedSlot q _ (offset_in (e.geometry.slot q)
    (show inside (p.slotRegion q) (p.slot q) 8 from ⟨Nat.le_refl _,Nat.le_refl _⟩) hi)

theorem fetched {base : Address} {bs : List UInt8}
    (e : Loaded l p s) (f : Frame p s.mem t.mem)
    (img : Executable s.mem base bs)
    (area : ∀ v, (Region.mk base bs.length).Contains v → p.localCode .arm v)
    (valid : (Region.mk base bs.length).Valid)
    (i : Fin (words bs).length) (ins : Instr) (dec : decode (words bs)[i.val] = some ins)
    (pc : t.pc = plus base (4*i.val)) (live : t.status = .Running)
    (tail : Segment (engine p) p ((prog p).evalInst ins t) es u) :
    Segment (engine p) p t (observe t ins :: es) u := by
  have fit : 4*i.val+4 ≤ bs.length := by
    have hi := i.isLt
    simp only [words,List.length_map,List.length_range] at hi
    omega
  have room : inside ⟨base,bs.length⟩ t.pc 4 := by
    rw [pc];exact inside_offset valid (d := 4*i.val) fit (by decide)
  have here (j : Nat) (hj : j < 4) := area _ (offset_in valid room hj)
  obtain ⟨align,exec,eq⟩ := img i
  have h : (prog p).fetchMem t.mem t.pc = some ins := by
    have reads := MemoryFrame.read32 f t.pc (fun j hj => e.geometry.protectedCode _ (here j hj))
    unfold Program.fetchMem
    change (if false then none else if _ then none else if !_ then none else _) = _
    rw [reads,MemoryFrame.executable f,pc]
    simp only [Bool.false_eq_true,if_false,align,exec,Bool.not_true,eq,dec]
    rfl
  refine Segment.step e.geometry (by change p.localCode .arm t.pc;simpa using here 0 (by decide)) ?_ tail
  simp only [engine,live,h]
  rfl

theorem bodyStep (e : Loaded l p s) (f : Frame p s.mem t.mem)
    (i : Fin (words (image .arm).code).length) (ins : Instr)
    (dec : decode (words (image .arm).code)[i.val] = some ins)
    (pc : t.pc = plus p.entry (4*i.val)) (live : t.status = .Running)
    (tail : Segment (engine p) p ((prog p).evalInst ins t) es u) :
    Segment (engine p) p t (observe t ins :: es) u :=
  fetched e f e.program (fun _ => Or.inl) e.geometry.code i ins dec pc live tail

theorem bridgeStep (q : Query) (e : Loaded l p s) (f : Frame p s.mem t.mem)
    (i : Fin (words ((image .arm).native q).stub).length) (ins : Instr)
    (dec : decode (words ((image .arm).native q).stub)[i.val] = some ins)
    (pc : t.pc = plus (p.stub q) (4*i.val)) (live : t.status = .Running)
    (tail : Segment (engine p) p ((prog p).evalInst ins t) es u) :
    Segment (engine p) p t (observe t ins :: es) u :=
  fetched e f (e.stub q) (fun _ h => Or.inr ⟨q,h⟩) (e.geometry.stub q) i ins dec pc live tail

end Quic.ShellNow.ARM64
