import Expected.QuicShellSendX86
import Proofs.QuicShellUDPX86Decode
import Proofs.QuicShellSendPlan
import Proofs.QuicStreamAdvanceX86Memory

namespace Quic.ShellUDP.X86_64.SendProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86



variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

abbrev Frame (os : OS) (p : Key) :=
  MemoryFrame (fun x => (p.stack .send (profile os)).Contains x)

theorem Loaded.gates (e : Loaded .send os l p s) {x : Address}
    (hit : p.localCode .send (profile os) x) :
    (platform (profile os) != .linux && x == p.api 0) = false ∧
    (x == (image .send (profile os)).adapter+p.slide) = false ∧
    x ≠ p.ret := by
  have hx : x ≠ (image .send (profile os)).adapter+p.slide :=
    fun eq => e.geometry.adapter.1 (eq ▸ hit)
  refine ⟨?_,by simp [hx],fun eq => e.geometry.returns (eq ▸ hit)⟩
  by_cases h : platform (profile os) = .linux
  · simp [h]
  · have ne : x ≠ p.api 0 := fun eq => (e.geometry.external h).1 (eq ▸ hit)
    simp [ne]

theorem Loaded.protect (e : Loaded .send os l p s) (x : Address)
    (hit : p.localCode .send (profile os) x) :
    ¬ ((p.stack .send (profile os)).Contains x) :=
  (e.geometry.protectedCode x hit).1

theorem Loaded.slotValue (e : Loaded .send os l p s) (f : Frame os p s.mem t.mem)
    (j : Nat) (h : j < (image .send (profile os)).imports.length) :
    let b := (image .send (profile os)).imports[j]
    t.mem.readSize .q (b.slot+p.slide) = binding p j := by
  let b := (image .send (profile os)).imports[j]
  have mem : b ∈ (image .send (profile os)).imports := List.getElem_mem h
  refine (MemoryFrame.read64 f _ ?_).trans (e.slots j h).1
  intro i hi hit
  have cell := (e.geometry.imports b mem).2.1
  have member := offset_in cell
    (show inside (b.cell p) (b.slot+p.slide) 8 from ⟨Nat.le_refl _,Nat.le_refl _⟩) hi
  have gone := e.geometry.protectedSlot _ ⟨b,mem,member⟩
  exact gone.1 hit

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

theorem Loaded.reads (e : Loaded .send os l p s) (f : Frame os p s.mem t.mem)
    {base : Address} {bs : List UInt8} (img : reads s.mem.read base bs)
    (valid : (Region.mk base bs.length).Valid)
    (area : ∀ x, (Region.mk base bs.length).Contains x → p.localCode .send (profile os) x) :
    reads t.mem.read base bs := by
  intro j hj
  exact (f _ (Loaded.protect e _ (area _ (offset_in valid
    (show inside ⟨base,bs.length⟩ base bs.length from ⟨Nat.le_refl _,Nat.le_refl _⟩) hj)))).trans
      (img j hj)

theorem bodyFetch (e : Loaded .send os l p s) (f : Frame os p s.mem t.mem)
    (off n : Nat) (fit : off+n ≤ (image .send (profile os)).code.length) (pos : 0 < n)
    (i : Decoded) (dec : decode (((image .send (profile os)).code.drop off).take n) = some i)
    (pc : t.rip = plus p.entry off) (live : t.ms = none) :
    (p.body .send (profile os)).Contains t.rip ∧ fetch t n = some i := by
  refine ⟨?_,fetched live pc (Loaded.reads e f e.linked.body e.geometry.code (fun _ => Or.inl)) fit i dec⟩
  rw [pc]
  exact offset_in e.geometry.code
    (show inside (p.body .send (profile os)) p.entry (image .send (profile os)).code.length from
      ⟨Nat.le_refl _,Nat.le_refl _⟩) (show off < (image .send (profile os)).code.length by omega)

theorem bodyStep (e : Loaded .send os l p s) (f : Frame os p s.mem t.mem)
    (off n : Nat) (fit : off+n ≤ (image .send (profile os)).code.length) (pos : 0 < n)
    (w : width .send (profile os) off = n) (i : Instr)
    (dec : decode (((image .send (profile os)).code.drop off).take n) = some (.ordinary i))
    (pc : t.rip = plus p.entry off) (live : t.ms = none)
    (tail : Segment (engine os p) p.ret (step i t) es u) :
    Segment (engine os p) p.ret t (.cpu (observe t i) :: es) u := by
  obtain ⟨hit,read⟩ := bodyFetch e f off n fit pos _ dec pc live
  obtain ⟨first,child,back⟩ := Loaded.gates e (.inl hit)
  have no : ((image .send (profile os)).imports.any (fun b => b.thunk+p.slide == t.rip)) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨b,mem,same⟩ := List.any_eq_true.mp h
    have size : 0 < b.code.length := by
      cases os <;> simp [profile,Quic.ShellSockaddr.X86_64.profile,image] at mem <;> subst b <;> decide
    apply (e.geometry.imports b mem).2.2 _ hit
    rw [← beq_iff_eq.mp same]
    exact ⟨Nat.le_refl _,Nat.lt_add_of_pos_right size⟩
  have d : (t.rip-p.entry).toNat = off := by
    have valid : p.entry.toNat + (image .send (profile os)).code.length ≤ 2^64 := e.geometry.code
    rw [pc,plus,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  refine .next (fun h => back (Option.some.inj h)) ?_ tail
  change advance .send (profile os) p t = _
  simp only [advance,live,Option.isNone_none,first,child,no,Bool.false_eq_true,if_false,d,w,read]
  rfl

theorem bridgeStep (e : Loaded .send os l p s) (f : Frame os p s.mem t.mem)
    (b : Stub) (mem : b ∈ (image .send (profile os)).imports) (len : b.code.length = 6)
    (i : Instr) (dec : decode b.code = some (.ordinary i))
    (pc : t.rip = b.thunk+p.slide) (live : t.ms = none)
    (tail : Segment (engine os p) p.ret (step i t) es u) :
    Segment (engine os p) p.ret t (.cpu (observe t i) :: es) u := by
  have hit : p.localCode .send (profile os) t.rip := by
    refine .inr ⟨b,mem,?_⟩
    rw [pc]
    exact ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (show 0 < b.code.length by omega)⟩
  obtain ⟨first,child,back⟩ := Loaded.gates e hit
  have matchStub : ((image .send (profile os)).imports.any (fun b => b.thunk+p.slide == t.rip)) = true :=
    List.any_eq_true.mpr ⟨b,mem,beq_iff_eq.mpr pc.symm⟩
  have img := Loaded.reads e f (e.linked.veneer b mem) (e.geometry.imports b mem).1
    (fun _ h => .inr ⟨b,mem,h⟩)
  have loc : t.rip = plus (b.thunk+p.slide) 0 := by simpa [plus] using pc
  have read := fetched live loc img (n := 6) (by omega) (.ordinary i)
    (by rw [List.drop_zero,← len,List.take_length];exact dec)
  refine .next (fun h => back (Option.some.inj h)) ?_ tail
  change advance .send (profile os) p t = _
  simp only [advance,live,Option.isNone_none,first,child,matchStub,Bool.false_eq_true,
    if_false,if_true,read]
  rfl

end Quic.ShellUDP.X86_64.SendProof
