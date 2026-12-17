import Proofs.QuicShellBindPath
import Expected.QuicShellBindARM64
import Proofs.QuicShellBindARM64Decode
import Proofs.QuicShellBindFlow
import Proofs.QuicStreamAdvanceARM64Memory

namespace Quic.ShellUDP.Bind.ARM64.BindProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64



variable {env : ShellBind.Replies}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

abbrev Frame (os : OS) (p : Key) :=
  MemoryFrame (fun x => (p.stack .bind (profile os)).Contains x ∨ p.part.Contains x ∨ (p.buffer .bind).Contains x)

theorem Loaded.gates (e : Loaded .bind os l p s) {x : Address}
    (hit : p.localCode .bind (profile os) x) :
    gate (profile os) p x = none ∧ x ≠ p.ret :=
  ⟨e.geometry.dispatch x hit,fun eq => e.geometry.returns (eq ▸ hit)⟩

theorem Loaded.protect (e : Loaded .bind os l p s) (x : Address)
    (hit : p.localCode .bind (profile os) x) :
    ¬ ((p.stack .bind (profile os)).Contains x ∨ p.part.Contains x ∨ (p.buffer .bind).Contains x) :=
  fun bad => bad.elim (e.geometry.protectedCode x hit).1
    (fun h => h.elim (fun hl => (e.geometry.listApart x hl).2.1 hit) (e.geometry.protectedCode x hit).2.1)

theorem Loaded.slotValue (e : Loaded .bind os l p s) (f : Frame os p s.mem t.mem)
    (j : Nat) (h : j < (image .bind (profile os)).imports.length) :
    let b := (image .bind (profile os)).imports[j]
    t.mem.read64 (b.slot+p.slide) = binding p j := by
  let b := (image .bind (profile os)).imports[j]
  have mem : b ∈ (image .bind (profile os)).imports := List.getElem_mem h
  refine (MemoryFrame.read64 f _ ?_).trans (e.slots j h).2.1
  intro i hi hit
  have cell := (e.geometry.imports b mem).2.1
  have member := offset_in cell
    (show inside (b.cell p) (b.slot+p.slide) 8 from ⟨Nat.le_refl _,Nat.le_refl _⟩) hi
  have gone := e.geometry.protectedSlot _ ⟨b,mem,member⟩
  exact hit.elim gone.1 (fun u => u.elim (fun hl => e.geometry.listSlots _ hl ⟨b,mem,member⟩) gone.2)

theorem fetched {base : Address} {bs : List UInt8}
    (e : Loaded .bind os l p s) (f : Frame os p s.mem t.mem)
    (img : Executable s.mem base bs)
    (area : ∀ v, (Region.mk base bs.length).Contains v → p.localCode .bind (profile os) v)
    (valid : (Region.mk base bs.length).Valid)
    (i : Fin (words bs).length) (ins : Instr) (dec : decode (words bs)[i.val] = some ins)
    (pc : t.pc = plus base (4*i.val)) :
    p.localCode .bind (profile os) t.pc ∧ (prog .bind (profile os) p).fetchMem t.mem t.pc = some ins := by
  have fit : 4*i.val+4 ≤ bs.length := by
    have hi := i.isLt
    simp only [words,List.length_map,List.length_range] at hi
    omega
  have room : inside ⟨base,bs.length⟩ t.pc 4 := by
    rw [pc];exact inside_offset valid (d := 4*i.val) fit (by decide)
  have here (j : Nat) (hj : j < 4) := area _ (offset_in valid room hj)
  obtain ⟨align,exec,eq⟩ := img i
  have h : (prog .bind (profile os) p).fetchMem t.mem t.pc = some ins := by
    have reads := MemoryFrame.read32 f t.pc (fun j hj => Loaded.protect e _ (here j hj))
    unfold Program.fetchMem
    change (if false then none else if _ then none else if !_ then none else _) = _
    rw [reads,MemoryFrame.executable f,pc]
    simp only [Bool.false_eq_true,if_false,align,exec,Bool.not_true,eq,dec]
    rfl
  exact ⟨by simpa using here 0 (by decide),h⟩

theorem stepAt (e : Loaded .bind os l p s) {i : Instr} (live : t.status = .Running)
    (fetch : p.localCode .bind (profile os) t.pc ∧ (prog .bind (profile os) p).fetchMem t.mem t.pc = some i)
    (ordinary : i ≠ .system false 0)
    (tail : Segment (engine os p env) p.ret ((prog .bind (profile os) p).evalInst i t) es u) :
    Segment (engine os p env) p.ret t (.cpu (observe t i) :: es) u := by
  obtain ⟨first,back⟩ := Loaded.gates e fetch.1
  refine .next (fun h => back (Option.some.inj h)) ?_ tail
  change advance .bind (profile os) p t = _
  simp only [advance,live,first,fetch.2,
    Option.bind_eq_bind,Option.bind_some]
  split
  · contradiction
  · rfl

theorem bodyStep (e : Loaded .bind os l p s) (f : Frame os p s.mem t.mem)
    (i : Fin (words (image .bind (profile os)).code).length) (ins : Instr)
    (dec : decode (words (image .bind (profile os)).code)[i.val] = some ins)
    (pc : t.pc = plus p.entry (4*i.val)) (live : t.status = .Running)
    (ordinary : ins ≠ .system false 0)
    (tail : Segment (engine os p env) p.ret ((prog .bind (profile os) p).evalInst ins t) es u) :
    Segment (engine os p env) p.ret t (.cpu (observe t ins) :: es) u :=
  stepAt e live (fetched e f e.program (fun _ => Or.inl) e.geometry.code i ins dec pc) ordinary tail

theorem bridgeStep (e : Loaded .bind os l p s) (f : Frame os p s.mem t.mem)
    (b : Stub) (mem : b ∈ (image .bind (profile os)).imports)
    (i : Fin (words b.code).length) (ins : Instr)
    (dec : decode (words b.code)[i.val] = some ins)
    (pc : t.pc = plus (b.thunk+p.slide) (4*i.val)) (live : t.status = .Running)
    (ordinary : ins ≠ .system false 0)
    (tail : Segment (engine os p env) p.ret ((prog .bind (profile os) p).evalInst ins t) es u) :
    Segment (engine os p env) p.ret t (.cpu (observe t ins) :: es) u :=
  stepAt e live (fetched e f (e.stubs b mem) (fun _ h => .inr ⟨b,mem,h⟩)
    (e.geometry.imports b mem).1 i ins dec pc) ordinary tail

end Quic.ShellUDP.Bind.ARM64.BindProof
