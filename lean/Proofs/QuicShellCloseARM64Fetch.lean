import Proofs.QuicShellCloseARM64Memory

namespace Quic.ShellClose.ARM64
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
  MemoryFrame (fun x => (p.stack (profile os)).Contains x ∨ p.context.Contains x)

theorem Loaded.gates (e : Loaded os l p s) {x : Address}
    (hit : p.localCode (profile os) x) :
    (platform (profile os) != .linux && x == p.closeAPI) = false ∧
    (platform (profile os) == .windows && x == p.cleanupAPI) = false ∧ x ≠ p.ret := by
  refine ⟨?_,?_,fun eq => e.geometry.returns (eq ▸ hit)⟩
  · by_cases h : platform (profile os) = .linux
    · simp [h]
    · have hx : x ≠ p.closeAPI := fun eq => (e.geometry.external h).1 (eq ▸ hit)
      simp [hx]
  · by_cases h : platform (profile os) = .windows
    · have hx : x ≠ p.cleanupAPI := fun eq => (e.geometry.second h).1 (eq ▸ hit)
      simp [hx]
    · simp [h]

theorem Loaded.protect (e : Loaded os l p s) (x : Address)
    (hit : p.localCode (profile os) x) :
    ¬ ((p.stack (profile os)).Contains x ∨ p.context.Contains x) :=
  fun h => h.elim (e.geometry.protectedCode x hit).1 (e.geometry.protectedCode x hit).2.1

theorem Loaded.slotValue (e : Loaded os l p s) (f : Frame os p s.mem t.mem)
    (j : Nat) (h : j < (image (profile os)).imports.length) :
    let b := (image (profile os)).imports[j]
    t.mem.read64 (b.slot+p.slide) = binding p j := by
  let b := (image (profile os)).imports[j]
  have mem : b ∈ (image (profile os)).imports := List.getElem_mem h
  refine (MemoryFrame.read64 f _ ?_).trans (e.slots j h).2.1
  intro i hi hit
  have cell := (e.geometry.imports b mem).2.1
  have member := offset_in cell
    (show inside (b.cell p) (b.slot+p.slide) 8 from ⟨Nat.le_refl _,Nat.le_refl _⟩) hi
  have gone := e.geometry.protectedSlot _ ⟨b,mem,member⟩
  exact hit.elim gone.1 gone.2

theorem fetched {base : Address} {bs : List UInt8}
    (e : Loaded os l p s) (f : Frame os p s.mem t.mem)
    (img : Executable s.mem base bs)
    (area : ∀ v, (Region.mk base bs.length).Contains v → p.localCode (profile os) v)
    (valid : (Region.mk base bs.length).Valid)
    (i : Fin (words bs).length) (ins : Instr) (dec : decode (words bs)[i.val] = some ins)
    (pc : t.pc = plus base (4*i.val)) :
    p.localCode (profile os) t.pc ∧ (prog (profile os) p).fetchMem t.mem t.pc = some ins := by
  have fit : 4*i.val+4 ≤ bs.length := by
    have hi := i.isLt
    simp only [words,List.length_map,List.length_range] at hi
    omega
  have room : inside ⟨base,bs.length⟩ t.pc 4 := by
    rw [pc];exact inside_offset valid (d := 4*i.val) fit (by decide)
  have here (j : Nat) (hj : j < 4) := area _ (offset_in valid room hj)
  obtain ⟨align,exec,eq⟩ := img i
  have h : (prog (profile os) p).fetchMem t.mem t.pc = some ins := by
    have reads := MemoryFrame.read32 f t.pc (fun j hj => e.protect _ (here j hj))
    unfold Program.fetchMem
    change (if false then none else if _ then none else if !_ then none else _) = _
    rw [reads,MemoryFrame.executable f,pc]
    simp only [Bool.false_eq_true,if_false,align,exec,Bool.not_true,eq,dec]
    rfl
  exact ⟨by simpa using here 0 (by decide),h⟩

theorem stepAt (e : Loaded os l p s) {i : Instr} (live : t.status = .Running)
    (fetch : p.localCode (profile os) t.pc ∧ (prog (profile os) p).fetchMem t.mem t.pc = some i)
    (ordinary : i ≠ .system false 0)
    (tail : Segment (engine os p) p.ret ((prog (profile os) p).evalInst i t) es u) :
    Segment (engine os p) p.ret t (.cpu (observe t i) :: es) u := by
  obtain ⟨first,second,back⟩ := e.gates fetch.1
  refine .next (fun h => back (Option.some.inj h)) ?_ tail
  change advance (profile os) p t = _
  simp only [advance,live,first,second,Bool.false_eq_true,if_false,fetch.2,
    Option.bind_eq_bind,Option.bind_some]
  split
  · contradiction
  · rfl

theorem bodyStep (e : Loaded os l p s) (f : Frame os p s.mem t.mem)
    (i : Fin (words (image (profile os)).code).length) (ins : Instr)
    (dec : decode (words (image (profile os)).code)[i.val] = some ins)
    (pc : t.pc = plus p.entry (4*i.val)) (live : t.status = .Running)
    (ordinary : ins ≠ .system false 0)
    (tail : Segment (engine os p) p.ret ((prog (profile os) p).evalInst ins t) es u) :
    Segment (engine os p) p.ret t (.cpu (observe t ins) :: es) u :=
  stepAt e live (fetched e f e.program (fun _ => Or.inl) e.geometry.code i ins dec pc) ordinary tail

theorem bridgeStep (e : Loaded os l p s) (f : Frame os p s.mem t.mem)
    (b : Stub) (mem : b ∈ (image (profile os)).imports)
    (i : Fin (words b.code).length) (ins : Instr)
    (dec : decode (words b.code)[i.val] = some ins)
    (pc : t.pc = plus (b.thunk+p.slide) (4*i.val)) (live : t.status = .Running)
    (ordinary : ins ≠ .system false 0)
    (tail : Segment (engine os p) p.ret ((prog (profile os) p).evalInst ins t) es u) :
    Segment (engine os p) p.ret t (.cpu (observe t ins) :: es) u :=
  stepAt e live (fetched e f (e.stubs b mem) (fun _ h => .inr ⟨b,mem,h⟩)
    (e.geometry.imports b mem).1 i ins dec pc) ordinary tail

end Quic.ShellClose.ARM64
