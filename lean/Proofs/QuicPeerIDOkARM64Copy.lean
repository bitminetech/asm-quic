import Proofs.QuicCopyARM64
import Proofs.QuicPeerIDOkARM64Call
namespace Quic.PeerIDOk.ARM64
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
variable {base delta a p : Address} {s t u : State}


open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)
open Quic.MessageHash.ARM64 (writable)
variable {i j k n : Nat} {m l : Memory} {q : Bool} {v : State} {x : Address}

theorem Stable.copy (h : Stable s m) (e : Entry base delta s) :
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

def copyLog (base : Address) (s : State) (q : Bool) :=
  expectedTrace (copyPC base) (dest s q) (host s) (loc s 304) (size s)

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


structure Span (s : State) (q : Bool) : Prop where
  lo : 24 ≤ destIndex q
  fits : destIndex q + size s ≤ 152 ∨ (160 ≤ destIndex q ∧ destIndex q + size s ≤ 202)

theorem span (e : Entry base delta s) (mode : q = decide (size s ≤ 42)) : Span s q := by
  refine ⟨by cases q <;> decide,?_⟩
  have := e.hostBound
  subst q
  by_cases hs : size s ≤ 42 <;> simp [destIndex,hs] <;> omega

theorem Span.busy (g : Span s q) (e : Entry base delta s) (hi : i < size s) :
    ¬protectedAt s (Quic.Copy.address (dest s q) i) := by
  have := g.fits
  rw [Quic.Copy.address,dest,locAdd]
  exact locBusy e (k:=size s) (.inl (by omega)) hi

theorem Span.separate (g : Span s q) (e : Entry base delta s) :
    Quic.Copy.Separated (dest s q) (host s) (size s) := by
  intro p hit src
  have := g.fits
  have := e.room
  have := e.hostBound
  unfold Quic.Copy.Inside at hit src
  rw [hostNat e] at src
  rw [dest,locNat e (by omega)] at hit
  have out := e.tlsFree p (by unfold Native.inside;omega)
  unfold free at out
  omega

structure Copied (base : Address) (s t : State) (q : Bool) : Prop where
  pc : t.pc = offset base (resume q)
  live : t.status = .Running
  sp : t.sp = buf s
  bp : reg t 20 = tls s
  count : reg t 21 = BitVec.ofNat 64 (size s)
  mode : q = decide (size s ≤ 42)
  stable : Stable s t.mem
  header : Header s t.mem q
  bytes : collect t.mem.read8 (dest s q) (size s) = collect s.mem.read8 (host s) (size s)

theorem copied (e : Entry base delta s) (h : CopyStart base s t q) :
    ∃ u, Executes (copyPC base) (copyLog base s q) t u ∧ (copyLog base s q).length ≤ 646 ∧ Copied base s u q := by
  have g := span e h.mode
  have fit := g.fits
  have lo := g.lo
  have bound := e.hostBound
  have room := e.room
  have hostEnd := e.tlsEnd
  have img := h.stable.copy e
  have arg : getCount t = loc s 304 := h.arg
  have src : getSrc t = host s := h.src
  have dst : getDst t = dest s q := h.dst
  have read : t.mem.canRead (getCount t) 8 = true := by
    rw [arg];exact h.stable.read e (by decide)
  have len : (t.mem.read64 (getCount t)).toNat = size s := by
    rw [arg,h.amount,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have perm : ∀ i j, i+j ≤ (t.mem.read64 (getCount t)).toNat →
      t.mem.canRead (Quic.Copy.address (getSrc t) i) j = true ∧
      t.mem.canWrite (Quic.Copy.address (getDst t) i) j = true := by
    rw [src,dst,len]
    intro i j hi
    constructor
    · apply h.stable.keep.readable
      change s.mem.canRead (offset (offset (tls s) 320) i) j = true
      rw [plus];exact e.tlsRead _ _ (by omega)
    · rw [Quic.Copy.address,dest,locAdd]
      exact h.stable.grant e (by omega)
  have sep : ∀ i, i < (t.mem.read64 (getCount t)).toNat → ∀ j, j < Quic.Copy.ARM64.words.length*4 →
      Quic.Copy.address (getDst t) i ≠ Quic.Copy.address (copyPC base) j := by
    rw [len,dst]
    intro i hi j hj eq
    apply g.busy e hi
    rw [eq];exact .inl (e.copyFree j hj)
  have last : (dest s q).toNat + size s ≤ 2^64 := by rw [dest,locNat e (by omega)];omega
  obtain ⟨u,run,limit,live,pc,_,copy,frame⟩ := Quic.Copy.ARM64.framedCall _ _ h.pc h.live img read perm sep
    (by rw [dst,len];exact last) (by rw [src,len,hostNat e];omega) (by rw [dst,src,len];exact g.separate e)
  obtain ⟨v,exec,cells⟩ := Quic.Copy.ARM64.cellsCall _ _ h.pc h.live img read perm sep
  obtain ⟨w,exec',rights,reads⟩ := Quic.Copy.ARM64.accessCall _ _ h.pc h.live img read perm sep
  have eq := uniqueCopy run exec rfl
  have eq' := uniqueCopy run exec' rfl
  subst v w
  rw [len,dst,src,arg] at run limit
  rw [len,dst,src] at copy
  rw [len,dst] at cells
  refine ⟨u,run,by unfold copyLog;omega,pc.trans h.lr,live,(congrArg State.sp frame.2).trans h.sp,?_,?_,h.mode,
    ⟨h.stable.keep.trans ⟨fun _ no => (no trivial).elim,rights,reads⟩,?_⟩,h.header.keep ?_,?_⟩
  · exact (frame.1 20 (by decide) (by decide) (by decide) (by decide)).trans h.bp
  · exact (frame.1 21 (by decide) (by decide) (by decide) (by decide)).trans h.count
  · intro p hp
    exact (cells p fun i hi eq => g.busy e hi (eq ▸ hp)).trans (h.stable.frame _ hp)
  · intro i hi
    apply cells
    intro j hj eq
    rw [Quic.Copy.address,dest,locAdd] at eq
    exact locSep e (by omega) (by omega) (by omega) eq
  · apply collect_same
    intro i hi
    have atDest : (offset (dest s q) i).toNat = (dest s q).toNat+i := offsetNat _ _ (by omega)
    have hit : Quic.Copy.Inside (dest s q) (size s) (offset (dest s q) i) := by
      unfold Quic.Copy.Inside;omega
    rw [copy _,if_pos hit,atDest,Nat.add_sub_cancel_left]
    change t.mem.read8 (offset (offset (tls s) 320) i) = s.mem.read8 (offset (offset (tls s) 320) i)
    rw [plus,Memory.read8,h.stable.tlsCell e _ (by omega)]
    rfl

end Quic.PeerIDOk.ARM64
