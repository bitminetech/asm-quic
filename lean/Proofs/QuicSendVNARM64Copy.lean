import Proofs.QuicSendVNARM64At
import Proofs.QuicSendVNSpan
import Proofs.QuicCopyARM64
namespace Quic.SendVN.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

variable {src : Address} {n ret : Nat} {before : View}
abbrev Range (s : State) := Span (data s) (pointers s) (stackFree s) (fun _ => True)

theorem Stable.copy (h : Stable s m) (e : Entry os base s) :
    Quic.Copy.ARM64.HasImage (copyPC base) m := by
  intro i
  have fit : i.val < 14 := i.isLt
  obtain ⟨al,exec,read⟩ := e.copyLoaded i
  let a := Quic.Copy.ARM64.site (copyPC base) i.val
  have same (j : Nat) (hj : j < 4) :
      m.cells (a + BitVec.ofNat 64 j) = s.mem.cells (a + BitVec.ofNat 64 j) := by
    rw [show a + BitVec.ofNat 64 j = offset (copyPC base) (4*i.val+j) from plus _ _ _]
    exact h.clearRead e (e.copyFree _ (by omega))
  refine ⟨al,?_,(read32_agrees _ _ _ same).trans read⟩
  change m.allPerm _ a 4 = true
  rw [allPerm_agrees s.mem m _ _ _ same]
  exact exec

open Quic.Copy.ARM64 (getDst getSrc getCount expectedTrace Executes Frame)

theorem uniqueCopy {xs ys} (first : Executes base xs s t) (second : Executes base ys s u)
    (length : xs.length = ys.length) : t = u := by
  induction first generalizing ys u with
  | stop => cases second <;> simp_all
  | next _ fetched _ ih =>
    cases second with
    | stop => simp at length
    | next _ fetched' following =>
      cases Option.some.inj (fetched.symm.trans fetched')
      exact ih following (by simpa using length)


structure CopyStart (base : Address) (s t : State) (before : View) (src : Address) (k n ret : Nat) : Prop where
  pc : t.pc = copyPC base
  live : t.status = .Running
  sp : t.sp = stack s
  header : reg t 20 = reg s 0
  size : reg t 21 = BitVec.ofNat 64 (packetSize (data s).d (data s).s)
  slot : reg t 22 = (data s).slot
  event : reg t 23 = reg s 23
  scratch : reg t 28 = reg s 28
  node : reg t 27 = reg s 27
  ready : Ready s t.mem before
  dst : reg t 0 = offset (data s).slot k
  srcEq : reg t 1 = src
  arg : reg t 2 = stack s+96
  amount : t.mem.read64 (stack s+96) = BitVec.ofNat 64 n
  lr : reg t 30 = offset base ret

def copyLog (base : Address) (s : State) (src : Address) (k n : Nat) :=
  expectedTrace (copyPC base) (offset (data s).slot k) src (stack s+96) n

theorem copied (e : Entry os base s) (h : CopyStart base s t before src k n ret)
    (g : Range s src k n) (source : Readable s.mem src n) :
    ∃ u, Executes (copyPC base) (copyLog base s src k n) t u ∧
      At base s u ret before ∧ reg u 22 = (data s).slot ∧ reg u 24 = reg t 24 ∧
      Quic.Copy.Copied t.mem.read8 u.mem.read8 (offset (data s).slot k) src n ∧
      collect u.mem.read8 (offset (data s).slot k) n = collect s.mem.read8 src n ∧
      u.mem.read64 (stack s+104) = t.mem.read64 (stack s+104) := by
  have bound := g.count
  have img := h.ready.stable.copy e
  have arg : getCount t = stack s+96 := h.arg
  have sr : getSrc t = src := h.srcEq
  have dst : getDst t = offset (data s).slot k := h.dst
  have read : t.mem.canRead (getCount t) 8 = true := by
    rw [arg];exact h.ready.stable.stackRead e (i:=96) (by decide)
  have len : (t.mem.read64 (getCount t)).toNat = n := by
    rw [arg,h.amount,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have perm : ∀ i j, i+j ≤ (t.mem.read64 (getCount t)).toNat →
      t.mem.canRead (Quic.Copy.address (getSrc t) i) j = true ∧
      t.mem.canWrite (Quic.Copy.address (getDst t) i) j = true := by
    rw [sr,dst,len]
    intro i j hi
    refine ⟨h.ready.stable.keep.readable _ _ (source i j hi),?_⟩
    change t.mem.canWrite (offset (offset (data s).slot k) i) j = true
    rw [plus];exact h.ready.permit e (by have := g.length;omega)
  have sep : ∀ i, i < (t.mem.read64 (getCount t)).toNat → ∀ j, j < Quic.Copy.ARM64.words.length*4 →
      Quic.Copy.address (getDst t) i ≠ Quic.Copy.address (copyPC base) j := by
    rw [len,dst]
    exact fun _ hi j hj => g.clear hi (e.copyFree j hj)
  obtain ⟨u,run,_,live,pc,_,copy,frame⟩ := Quic.Copy.ARM64.framedCall _ _ h.pc h.live img read perm sep
    (by rw [dst,len];exact g.bound) (by rw [sr,len];exact g.source.bound)
    (by rw [dst,sr,len];exact g.separate)
  obtain ⟨v,exec,cells⟩ := Quic.Copy.ARM64.cellsCall _ _ h.pc h.live img read perm sep
  obtain ⟨w,exec',rights,reads⟩ := Quic.Copy.ARM64.accessCall _ _ h.pc h.live img read perm sep
  have eq := uniqueCopy run exec rfl
  have eq' := uniqueCopy run exec' rfl
  subst v w
  rw [len,dst,sr,arg] at run
  rw [len,dst,sr] at copy
  rw [len,dst] at cells
  refine ⟨u,run,⟨pc.trans h.lr,live,(congrArg State.sp frame.2).trans h.sp,?_,?_,?_,?_,?_,?_⟩,
    ?_,?_,copy,g.copied copy ?_,?_⟩
  · exact (frame.1 20 (by decide) (by decide) (by decide) (by decide)).trans h.header
  · exact (frame.1 21 (by decide) (by decide) (by decide) (by decide)).trans h.size
  · exact (frame.1 23 (by decide) (by decide) (by decide) (by decide)).trans h.event
  · exact (frame.1 28 (by decide) (by decide) (by decide) (by decide)).trans h.scratch
  · exact (frame.1 27 (by decide) (by decide) (by decide) (by decide)).trans h.node
  · refine ⟨⟨h.ready.stable.keep.trans ⟨fun _ no => (no trivial).elim,rights,reads⟩,?_⟩,
      g.slot,h.ready.reserved.update g.slot g.start g.stop (fun _ _ sep => copyOutside copy sep)⟩
    intro p hp
    refine (cells p ?_).trans (h.ready.stable.frame _ hp)
    intro i hi eq
    change p = offset (offset (data s).slot k) i at eq
    rw [plus] at eq
    exact g.slot.apart (by have := g.length;omega) (h.ready.outside e hp) eq
  · exact (frame.1 22 (by decide) (by decide) (by decide) (by decide)).trans h.slot
  · exact frame.1 24 (by decide) (by decide) (by decide) (by decide)
  · intro a ha
    simp only [Memory.read8,h.ready.stable.clearRead e ha]
  · apply read64_agrees
    intro j hj
    apply cells
    intro i hi eq
    change offset (offset (stack s) 104) j = offset (offset (data s).slot k) i at eq
    rw [plus,plus] at eq
    have outside := (g.slot.bytes.get (k+i) (by have := g.length;omega)).1
    rw [← eq] at outside
    exact slotBusy e (by omega) outside

#print axioms copied
end Quic.SendVN.ARM64
