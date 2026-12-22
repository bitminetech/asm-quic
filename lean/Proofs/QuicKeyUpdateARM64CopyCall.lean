import Proofs.QuicKeyUpdateARM64Children
import Proofs.QuicHkdfExtractARM64Leaf

namespace Quic.KeyUpdate.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash (offset addOffset)
open Quic.HkdfExtract (within atByte)
open Quic.TPWrite.ARM64.Access (Retained)
open Quic.ExpandLabel.ARM64 (OS Readable)

set_option maxRecDepth 25000
set_option maxHeartbeats 2800000
variable {base delta a p : Address} {s t u v : State} {os : OS}



open Quic.NextRxKeys.ARM64 (wordRead)
variable {x y : State} {d : Side} {ra : Address}


open Quic.Copy.ARM64 (getDst getSrc getCount expectedTrace Executes Frame)
open Quic.HkdfExtract (inside)
open Quic.ExpandLabel (collect_eq)

variable {i k : Nat} {src : Address}

theorem Resident.copyImage (h : Resident base s t) (e : Entry base s) :
    Quic.Copy.ARM64.HasImage (copyPC base) t.mem := by
  intro i
  have fit : i.val < 14 := i.isLt
  obtain ⟨al,exec,read⟩ := e.copyCode i
  let a := Quic.Copy.ARM64.site (copyPC base) i.val
  have same (j : Nat) (hj : j < 4) :
      t.mem.cells (a + BitVec.ofNat 64 j) = s.mem.cells (a + BitVec.ofNat 64 j) := by
    rw [show a + BitVec.ofNat 64 j = offset (copyPC base) (4*i.val+j) from Quic.HkdfExtract.plus _ _ _]
    exact h.cells _ (e.copyFree _ (by omega))
  refine ⟨al,?_,(read32_agrees _ _ _ same).trans read⟩
  change t.mem.allPerm _ a 4 = true
  rw [allPerm_agrees s.mem t.mem _ _ _ same]
  exact exec

structure CopyArgs (base : Address) (s t : State) (src : Address) (i k : Nat) (ra : Address) :
    Prop extends Resident base s t where
  pc : t.pc = copyPC base
  link : reg t 30 = ra
  fromAddr : reg t 1 = src
  dest : reg t 0 = field (pointers base s) i
  ptr : reg t 2 = inner s+128
  length : t.mem.read64 (inner s+128) = BitVec.ofNat 64 k

structure Transfer (base : Address) (s : State) (src : Address) (i k : Nat) : Prop where
  range : i+k ≤ 2024
  size : k = 32 ∨ k = 48
  write : Allowed i k
  source : src.toNat+k ≤ 2^64
  separate : Quic.Copy.Separated (field (pointers base s) i) src k
  permissions : ∀ j n, j+n ≤ k → s.mem.canRead (offset src j) n = true ∧
    s.mem.canWrite (offset (field (pointers base s) i) j) n = true

def copyLog (base : Address) (s : State) (src : Address) (i k : Nat) :=
  expectedTrace (copyPC base) (field (pointers base s) i) src (inner s+128) k

structure AfterCopy (base : Address) (s t u : State) (src : Address) (i k : Nat) (ra : Address) :
    Prop extends Resident base s u where
  pc : u.pc = ra
  record : Copied (bottom s) 1824 (pointers base s) src i k t.mem.read8 u.mem.read8
  space : reg u 21 = reg t 21
  index : reg u 22 = reg t 22
  secret : reg u 23 = reg t 23

theorem lengthPtr (s : State) : inner s+128 = offset (stack s) (8*12) := by
  unfold inner stack offset
  bv_omega

theorem copyCall (e : Entry base s) (h : CopyArgs base s t src i k ra)
    (g : Transfer base s src i k) :
    ∃ u, Executes (copyPC base) (copyLog base s src i k) t u ∧ AfterCopy base s t u src i k ra := by
  have img := h.copyImage e
  have arg : getCount t = inner s+128 := h.ptr
  have dst : getDst t = field (pointers base s) i := h.dest
  have sr : getSrc t = src := h.fromAddr
  have read : t.mem.canRead (getCount t) 8 = true := by
    rw [arg,lengthPtr];exact h.keep.readable _ _ (e.readStack _ (by decide))
  have sk := g.size
  have len : (t.mem.read64 (getCount t)).toNat = k := by
    rw [arg,h.length,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have perm : ∀ j n, j+n ≤ (t.mem.read64 (getCount t)).toNat →
      t.mem.canRead (Quic.Copy.address (getSrc t) j) n = true ∧
      t.mem.canWrite (Quic.Copy.address (getDst t) j) n = true := by
    rw [sr,dst,len]
    intro j n fit
    obtain ⟨rd,wr⟩ := g.permissions j n fit
    rw [Quic.MessageHash.ARM64.writable h.keep]
    exact ⟨h.keep.readable _ _ rd,wr⟩
  have pos : 0 < k := by omega
  have fit := (e.inputs.span g.range pos).bound
  have sep : ∀ j, j < (t.mem.read64 (getCount t)).toNat → ∀ z, z < Quic.Copy.ARM64.words.length*4 →
      Quic.Copy.address (getDst t) j ≠ Quic.Copy.address (copyPC base) z := by
    rw [len,dst]
    intro j hj z hz eq
    have away := (e.copyFree z hz).2
    rw [scopeEq base] at away
    apply away
    change atByte _ _ = offset (copyPC base) z at eq
    rw [← eq]
    exact e.inputs.allow g.write pos (inside fit hj)
  obtain ⟨u,run,_,live,rip,_,data,frame⟩ := Quic.Copy.ARM64.framedCall _ _ h.pc h.live img read perm sep
    (by rw [dst,len];exact fit) (by rw [sr,len];exact g.source) (by rw [dst,sr,len];exact g.separate)
  obtain ⟨v,exec,cells⟩ := Quic.Copy.ARM64.cellsCall _ _ h.pc h.live img read perm sep
  obtain ⟨w,exec',rights,reads⟩ := Quic.Copy.ARM64.accessCall _ _ h.pc h.live img read perm sep
  have eq := Quic.HkdfExtract.ARM64.uniqueCopy run exec rfl
  have eq' := Quic.HkdfExtract.ARM64.uniqueCopy run exec' rfl
  subst v w
  rw [len,dst,sr,arg] at run
  rw [len,dst,sr] at data
  rw [len,dst] at cells
  have stable (a : Address) (far : ¬within (field (pointers base s) i) k a) :
      u.mem.cells a = t.mem.cells a := by
    apply cells
    rintro j hj rfl
    exact far (inside fit hj)
  have regs (r : Fin 11) : reg u (BitVec.ofNat 5 (19+r.val)) = reg t (BitVec.ofNat 5 (19+r.val)) := by
    have cases : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact frame.1 19 (by decide) (by decide) (by decide) (by decide)
    · exact frame.1 20 (by decide) (by decide) (by decide) (by decide)
    · exact frame.1 21 (by decide) (by decide) (by decide) (by decide)
    · exact frame.1 22 (by decide) (by decide) (by decide) (by decide)
    · exact frame.1 23 (by decide) (by decide) (by decide) (by decide)
    · exact frame.1 24 (by decide) (by decide) (by decide) (by decide)
    · exact frame.1 25 (by decide) (by decide) (by decide) (by decide)
    · exact frame.1 26 (by decide) (by decide) (by decide) (by decide)
    · exact frame.1 27 (by decide) (by decide) (by decide) (by decide)
    · exact frame.1 28 (by decide) (by decide) (by decide) (by decide)
    · exact frame.1 29 (by decide) (by decide) (by decide) (by decide)
  have sp := congrArg State.sp frame.2
  change u.sp = t.sp at sp
  refine ⟨u,run,h.advance e sp live regs
    ⟨fun _ no => (no trivial).elim,rights,reads⟩ ?_,rip.trans h.link,⟨?_,?_⟩,regs 2,regs 3,regs 4⟩
  · exact fun a _ w => stable a (fun x => w (e.inputs.allow g.write pos x))
  · apply collect_eq
    intro j hj
    rw [data,if_pos (show Quic.Copy.Inside _ k _ from inside fit hj)]
    have delta : (atByte (field (pointers base s) i) j).toNat - (field (pointers base s) i).toNat = j := by
      rw [Quic.DeriveKeys.pos fit hj];omega
    rw [delta];rfl
  · intro a _ far
    simp only [Memory.read8,stable a far]

#print axioms copyCall
end Quic.KeyUpdate.ARM64
