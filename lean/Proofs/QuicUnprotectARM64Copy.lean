import Proofs.QuicUnprotectARM64Align

namespace Quic.Unprotect.ARM64
open Quic.HkdfExtract (atByte within plus Stack Delta inside)
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src : Address} {l : Memory}

theorem Local.copy (h : Local s m) (e : Entry os base s) (r : CopyCode base s) :
    Quic.Copy.ARM64.HasImage (copyPC base) m := by
  intro i
  have fit : i.val < 14 := i.isLt
  obtain ⟨al,exec,read⟩ := r.loaded i
  let a := Quic.Copy.ARM64.site (copyPC base) i.val
  have same (j : Nat) (hj : j < 4) :
      m.cells (a + BitVec.ofNat 64 j) = s.mem.cells (a + BitVec.ofNat 64 j) := by
    rw [show a + BitVec.ofNat 64 j = offset (copyPC base) (4*i.val+j) from plus _ _ _]
    exact h.unchanged _ (r.separate _ (by omega)).1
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



def copyLog (base : Address) (s : State) :=
  expectedTrace (copyPC base) (pointers s).hp.sample (pointers s).source (spot s 1712) 16

theorem copiedPath (e : Entry os base s) (r : CopyCode base s)
    (fit : (pointers s).fits) (h : Held s t) (pc : t.pc = copyPC base)
    (lr : reg t 30 = base+116) (ptr : reg t 2 = spot s 1712) :
    ∃ u, Executes (copyPC base) (copyLog base s) t u ∧ u.pc = base+116 ∧ Sampled s u := by
  have sr : getSrc t = (pointers s).source := h.src
  have k := h.fixed.stable.keep
  have img := h.fixed.copy e r
  have arg : getCount t = spot s 1712 := ptr
  have dst : getDst t = (pointers s).hp.sample := h.dst
  have read : t.mem.canRead (getCount t) 8 = true := by
    rw [arg];exact k.readable _ _ (e.stackRead 1712 8 (by decide))
  have len : (t.mem.read64 (getCount t)).toNat = 16 := by rw [arg,h.count];rfl
  have perm : ∀ i j, i+j ≤ (t.mem.read64 (getCount t)).toNat →
      t.mem.canRead (Quic.Copy.address (getSrc t) i) j = true ∧
      t.mem.canWrite (Quic.Copy.address (getDst t) i) j = true := by
    rw [sr,dst,len]
    intro i j bound
    constructor
    · apply k.readable
      rw [Args.sourceAt]
      change s.mem.canRead (atByte (atByte (reg s 1) ((reg s 2).toNat+4)) i) j = true
      rw [plus]
      change (reg s 2).toNat+20 ≤ (reg s 3).toNat at fit
      exact e.packetRead _ _ (by omega)
    · rw [Quic.MessageHash.ARM64.writable k]
      change s.mem.canWrite (atByte (atByte (reg s 4) 3368) i) j = true
      rw [plus]
      exact e.workWrite _ _ (by omega)
  have sep : ∀ i, i < (t.mem.read64 (getCount t)).toNat → ∀ j, j < Quic.Copy.ARM64.words.length*4 →
      Quic.Copy.address (getDst t) i ≠ Quic.Copy.address (copyPC base) j := by
    rw [len,dst]
    intro i hi j hj eq
    apply (r.separate j hj).2
    change atByte (pointers s).hp.sample i = offset (copyPC base) j at eq
    rw [← eq]
    exact e.buffers.touch (Nat.le_refl _) (inside e.buffers.dst.bound hi)
  have bound := e.buffers.dst.bound
  obtain ⟨u,run,_,live,rip,_,data,frame⟩ := Quic.Copy.ARM64.framedCall _ _ pc h.live img read perm sep
    (by rw [dst,len];exact bound) (by rw [sr,len];exact (e.buffers.source fit).bound) (by rw [dst,sr,len];exact e.buffers.separate fit)
  obtain ⟨v,exec,cells⟩ := Quic.Copy.ARM64.cellsCall _ _ pc h.live img read perm sep
  obtain ⟨w,exec',rights,reads⟩ := Quic.Copy.ARM64.accessCall _ _ pc h.live img read perm sep
  have eq := uniqueCopy run exec rfl
  have eq' := uniqueCopy run exec' rfl
  subst v w
  rw [len,dst,sr,arg] at run
  rw [len,dst,sr] at data
  rw [len,dst] at cells
  have outside : ∀ a, ¬within (pointers s).hp.sample 16 a → u.mem.cells a = t.mem.cells a := by
    intro a off
    apply cells
    rintro i hlt rfl
    exact off (inside bound hlt)
  refine ⟨u,run,rip.trans lr,live,(congrArg State.sp frame.2).trans h.sp,?_,?_,?_,?_,
    h.fixed.stable.nextSample e ⟨fun _ no => (no trivial).elim,rights,reads⟩ outside,
    e.buffers.transfer fit (fun _ off => h.fixed.same e off) data⟩
  · exact (frame.1 19 (by decide) (by decide) (by decide) (by decide)).trans h.key
  · exact (frame.1 20 (by decide) (by decide) (by decide) (by decide)).trans h.buf
  · exact (frame.1 21 (by decide) (by decide) (by decide) (by decide)).trans h.pn
  · exact (frame.1 24 (by decide) (by decide) (by decide) (by decide)).trans h.work

#print axioms copiedPath
end Quic.Unprotect.ARM64
