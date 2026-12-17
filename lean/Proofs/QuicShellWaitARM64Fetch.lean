import Expected.QuicShellWaitARM64
import Proofs.QuicShellTimeARM64Decode
import Proofs.QuicShellWaitARM64Scalar
import Proofs.QuicShellWaitPlan
import Proofs.QuicStreamAdvanceARM64Memory
import Proofs.QuicShellTimeCounter
import Proofs.QuicShellNowARM64Equal

namespace Quic.ShellTime.ARM64.WaitProof
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64



variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

abbrev Frame (os : OS) (p : Key) :=
  MemoryFrame (fun x => (p.stack .wait (profile os)).Contains x)

theorem Loaded.gates (e : Loaded .wait os l p s) {x : Address}
    (hit : p.localCode .wait (profile os) x) :
    (platform (profile os) != .linux && x == p.api 0) = false ∧
    (platform (profile os) != .linux && x == p.api 1) = false ∧
    (platform (profile os) == .windows && x == (image .wait (profile os)).counter+p.slide) = false ∧
    x ≠ p.ret := by
  have ext (i : Nat) (hi : i < 2) :
      (platform (profile os) != .linux && x == p.api i) = false := by
    by_cases h : platform (profile os) = .linux
    · simp [h]
    · have hx : x ≠ p.api i := fun eq => (e.geometry.external h i hi).1 (eq ▸ hit)
      simp [hx]
  refine ⟨ext 0 (by decide),ext 1 (by decide),?_,fun eq => e.geometry.returns (eq ▸ hit)⟩
  by_cases h : platform (profile os) = .windows
  · have hx : x ≠ (image .wait (profile os)).counter+p.slide :=
      fun eq => (e.geometry.counter h).1 (eq ▸ hit)
    simp [hx]
  · simp [h]

theorem Loaded.protect (e : Loaded .wait os l p s) (x : Address)
    (hit : p.localCode .wait (profile os) x) :
    ¬ ((p.stack .wait (profile os)).Contains x) :=
  (e.geometry.protectedCode x hit).1

theorem Loaded.slotValue (e : Loaded .wait os l p s) (f : Frame os p s.mem t.mem)
    (j : Nat) (h : j < (image .wait (profile os)).imports.length) :
    let b := (image .wait (profile os)).imports[j]
    t.mem.read64 (b.slot+p.slide) = binding p j := by
  let b := (image .wait (profile os)).imports[j]
  have mem : b ∈ (image .wait (profile os)).imports := List.getElem_mem h
  refine (MemoryFrame.read64 f _ ?_).trans (e.slots j h).2.1
  intro i hi hit
  have cell := (e.geometry.imports b mem).2.1
  have member := offset_in cell
    (show inside (b.cell p) (b.slot+p.slide) 8 from ⟨Nat.le_refl _,Nat.le_refl _⟩) hi
  have gone := e.geometry.protectedSlot _ ⟨b,mem,member⟩
  exact gone.1 hit

theorem fetched {base : Address} {bs : List UInt8}
    (e : Loaded .wait os l p s) (f : Frame os p s.mem t.mem)
    (img : Executable s.mem base bs)
    (area : ∀ v, (Region.mk base bs.length).Contains v → p.localCode .wait (profile os) v)
    (valid : (Region.mk base bs.length).Valid)
    (i : Fin (words bs).length) (ins : Instr) (dec : decode (words bs)[i.val] = some ins)
    (pc : t.pc = plus base (4*i.val)) :
    p.localCode .wait (profile os) t.pc ∧ (prog .wait (profile os) p).fetchMem t.mem t.pc = some ins := by
  have fit : 4*i.val+4 ≤ bs.length := by
    have hi := i.isLt
    simp only [words,List.length_map,List.length_range] at hi
    omega
  have room : inside ⟨base,bs.length⟩ t.pc 4 := by
    rw [pc];exact inside_offset valid (d := 4*i.val) fit (by decide)
  have here (j : Nat) (hj : j < 4) := area _ (offset_in valid room hj)
  obtain ⟨align,exec,eq⟩ := img i
  have h : (prog .wait (profile os) p).fetchMem t.mem t.pc = some ins := by
    have reads := MemoryFrame.read32 f t.pc (fun j hj => Loaded.protect e _ (here j hj))
    unfold Program.fetchMem
    change (if false then none else if _ then none else if !_ then none else _) = _
    rw [reads,MemoryFrame.executable f,pc]
    simp only [Bool.false_eq_true,if_false,align,exec,Bool.not_true,eq,dec]
    rfl
  exact ⟨by simpa using here 0 (by decide),h⟩

theorem stepAt (e : Loaded .wait os l p s) {i : Instr} (live : t.status = .Running)
    (fetch : p.localCode .wait (profile os) t.pc ∧ (prog .wait (profile os) p).fetchMem t.mem t.pc = some i)
    (ordinary : i ≠ .system false 0)
    (tail : Segment (engine os p) p.ret ((prog .wait (profile os) p).evalInst i t) es u) :
    Segment (engine os p) p.ret t (.cpu (observe t i) :: es) u := by
  obtain ⟨first,second,child,back⟩ := Loaded.gates e fetch.1
  refine .next (fun h => back (Option.some.inj h)) ?_ tail
  change advance .wait (profile os) p t = _
  simp only [advance,live,first,second,child,Bool.false_eq_true,if_false,fetch.2,
    Option.bind_eq_bind,Option.bind_some]
  split
  · contradiction
  · rfl

theorem bodyStep (e : Loaded .wait os l p s) (f : Frame os p s.mem t.mem)
    (i : Fin (words (image .wait (profile os)).code).length) (ins : Instr)
    (dec : decode (words (image .wait (profile os)).code)[i.val] = some ins)
    (pc : t.pc = plus p.entry (4*i.val)) (live : t.status = .Running)
    (ordinary : ins ≠ .system false 0)
    (tail : Segment (engine os p) p.ret ((prog .wait (profile os) p).evalInst ins t) es u) :
    Segment (engine os p) p.ret t (.cpu (observe t ins) :: es) u :=
  stepAt e live (fetched e f e.program (fun _ => Or.inl) e.geometry.code i ins dec pc) ordinary tail

theorem bridgeStep (e : Loaded .wait os l p s) (f : Frame os p s.mem t.mem)
    (b : Stub) (mem : b ∈ (image .wait (profile os)).imports)
    (i : Fin (words b.code).length) (ins : Instr)
    (dec : decode (words b.code)[i.val] = some ins)
    (pc : t.pc = plus (b.thunk+p.slide) (4*i.val)) (live : t.status = .Running)
    (ordinary : ins ≠ .system false 0)
    (tail : Segment (engine os p) p.ret ((prog .wait (profile os) p).evalInst ins t) es u) :
    Segment (engine os p) p.ret t (.cpu (observe t ins) :: es) u :=
  stepAt e live (fetched e f (e.stubs b mem) (fun _ h => .inr ⟨b,mem,h⟩)
    (e.geometry.imports b mem).1 i ins dec pc) ordinary tail

end Quic.ShellTime.ARM64.WaitProof
