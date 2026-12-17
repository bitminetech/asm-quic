import Proofs.QuicShellBindPath
import Expected.QuicShellBindX86
import Proofs.QuicShellBindX86Decode
import Proofs.QuicShellBindFlow
import Proofs.QuicStreamAdvanceX86Memory

namespace Quic.ShellUDP.Bind.X86_64.BindProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86



variable {env : ShellBind.Replies}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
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
    t.mem.readSize .q (b.slot+p.slide) = binding p j := by
  let b := (image .bind (profile os)).imports[j]
  have mem : b ∈ (image .bind (profile os)).imports := List.getElem_mem h
  refine (MemoryFrame.read64 f _ ?_).trans (e.slots j h).1
  intro i hi hit
  have cell := (e.geometry.imports b mem).2.1
  have member := offset_in cell
    (show inside (b.cell p) (b.slot+p.slide) 8 from ⟨Nat.le_refl _,Nat.le_refl _⟩) hi
  have gone := e.geometry.protectedSlot _ ⟨b,mem,member⟩
  exact hit.elim gone.1 (fun u => u.elim (fun hl => e.geometry.listSlots _ hl ⟨b,mem,member⟩) gone.2)

theorem fetched {off n : Nat} {base : Address} {bs : List UInt8} (_live : s.ms = none)
    (pc : s.rip = plus base off) (loaded : reads s.mem.read base bs)
    (fit : off + n ≤ bs.length) (i : Decoded)
    (dec : decode ((bs.drop off).take n) = some i) :
    fetch s n = some i := by
  have eq : (List.range n).map (fun j => UInt8.ofBitVec (s.mem.read (plus s.rip j))) =
      (bs.drop off).take n := by
    apply List.ext_getElem
    · simp only [List.length_map,List.length_range,List.length_take,List.length_drop]
      omega
    · intro j hj hj'
      have lt : j < n := by simpa only [List.length_map,List.length_range] using hj
      simp only [List.getElem_map,List.getElem_range,List.getElem_take,List.getElem_drop]
      have loc : plus s.rip j = plus base (off+j) := by
        rw [pc];simp [plus,BitVec.ofNat_add,BitVec.add_assoc]
      rw [loc,loaded (off+j) (by omega)]
  unfold fetch
  rw [eq];exact dec

theorem Loaded.reads (e : Loaded .bind os l p s) (f : Frame os p s.mem t.mem)
    {base : Address} {bs : List UInt8} (img : reads s.mem.read base bs)
    (valid : (Region.mk base bs.length).Valid)
    (area : ∀ x, (Region.mk base bs.length).Contains x → p.localCode .bind (profile os) x) :
    reads t.mem.read base bs := by
  intro j hj
  exact (f _ (Loaded.protect e _ (area _ (offset_in valid
    (show inside ⟨base,bs.length⟩ base bs.length from ⟨Nat.le_refl _,Nat.le_refl _⟩) hj)))).trans
      (img j hj)

theorem bodyFetch (e : Loaded .bind os l p s) (f : Frame os p s.mem t.mem)
    (off n : Nat) (fit : off+n ≤ (image .bind (profile os)).code.length) (pos : 0 < n)
    (i : Decoded) (dec : decode (((image .bind (profile os)).code.drop off).take n) = some i)
    (pc : t.rip = plus p.entry off) (live : t.ms = none) :
    (p.body .bind (profile os)).Contains t.rip ∧ fetch t n = some i := by
  refine ⟨?_,fetched live pc (Loaded.reads e f e.linked.body e.geometry.code (fun _ => Or.inl)) fit i dec⟩
  rw [pc]
  exact offset_in e.geometry.code
    (show inside (p.body .bind (profile os)) p.entry (image .bind (profile os)).code.length from
      ⟨Nat.le_refl _,Nat.le_refl _⟩) (show off < (image .bind (profile os)).code.length by omega)

theorem bodyStep (e : Loaded .bind os l p s) (f : Frame os p s.mem t.mem)
    (off n : Nat) (fit : off+n ≤ (image .bind (profile os)).code.length) (pos : 0 < n)
    (w : width .bind (profile os) off = n) (i : Instr)
    (dec : decode (((image .bind (profile os)).code.drop off).take n) = some (.ordinary i))
    (pc : t.rip = plus p.entry off) (live : t.ms = none)
    (tail : Segment (engine os p env) p.ret (step i t) es u) :
    Segment (engine os p env) p.ret t (.cpu (observe t i) :: es) u := by
  obtain ⟨hit,read⟩ := bodyFetch e f off n fit pos _ dec pc live
  obtain ⟨first,back⟩ := Loaded.gates e (.inl hit)
  have no : ((image .bind (profile os)).imports.any (fun b => b.thunk+p.slide == t.rip)) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨b,mem,same⟩ := List.any_eq_true.mp h
    have size : 0 < b.code.length := by
      have sizes : ∀ stub ∈ (image .bind (profile os)).imports, 0 < stub.code.length := by
        cases os <;> decide +kernel
      exact sizes b mem
    apply (e.geometry.imports b mem).2.2 _ hit
    rw [← beq_iff_eq.mp same]
    exact ⟨Nat.le_refl _,Nat.lt_add_of_pos_right size⟩
  have d : (t.rip-p.entry).toNat = off := by
    have valid : p.entry.toNat + (image .bind (profile os)).code.length ≤ 2^64 := e.geometry.code
    rw [pc,plus,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  refine .next (fun h => back (Option.some.inj h)) ?_ tail
  change advance .bind (profile os) p t = _
  simp only [advance,live,Option.isNone_none,first,no,Bool.false_eq_true,if_false,d,w,read]
  rfl

theorem bridgeStep (e : Loaded .bind os l p s) (f : Frame os p s.mem t.mem)
    (b : Stub) (mem : b ∈ (image .bind (profile os)).imports) (len : b.code.length = 6)
    (i : Instr) (dec : decode b.code = some (.ordinary i))
    (pc : t.rip = b.thunk+p.slide) (live : t.ms = none)
    (tail : Segment (engine os p env) p.ret (step i t) es u) :
    Segment (engine os p env) p.ret t (.cpu (observe t i) :: es) u := by
  have hit : p.localCode .bind (profile os) t.rip := by
    refine .inr ⟨b,mem,?_⟩
    rw [pc]
    exact ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (show 0 < b.code.length by omega)⟩
  obtain ⟨first,back⟩ := Loaded.gates e hit
  have matchStub : ((image .bind (profile os)).imports.any (fun b => b.thunk+p.slide == t.rip)) = true :=
    List.any_eq_true.mpr ⟨b,mem,beq_iff_eq.mpr pc.symm⟩
  have img := Loaded.reads e f (e.linked.veneer b mem) (e.geometry.imports b mem).1
    (fun _ h => .inr ⟨b,mem,h⟩)
  have loc : t.rip = plus (b.thunk+p.slide) 0 := by simpa [plus] using pc
  have read := fetched live loc img (n := 6) (by omega) (.ordinary i)
    (by rw [List.drop_zero,← len,List.take_length];exact dec)
  refine .next (fun h => back (Option.some.inj h)) ?_ tail
  change advance .bind (profile os) p t = _
  simp only [advance,live,Option.isNone_none,first,matchStub,if_true,read]
  rfl

end Quic.ShellUDP.Bind.X86_64.BindProof
