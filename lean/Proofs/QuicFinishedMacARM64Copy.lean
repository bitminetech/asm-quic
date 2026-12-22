import Proofs.QuicFinishedMacARM64Check

namespace Quic.FinishedMac.ARM64
open Quic.HkdfExtract (atByte within plus Stack Delta Header inside)
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src : Address} {l : Memory}


variable {delta : Address}

open Quic.ExpandLabel (collect_eq)

structure ForCopy (base : Address) (s t : State) : Prop where
  pc : t.pc = copyPC base
  live : t.status = .Running
  sp : t.sp = work s
  dst : reg t 22 = reg s 1
  data : Resident base s t.mem
  src : reg t 1 = tls s+616
  dest : reg t 0 = spot s 1488
  amount : t.mem.read64 (spot s 1776) = 32
  ptr : reg t 2 = spot s 1776
  lr : reg t 30 = base+192

def copySetup (base : Address) : List Event := [⟨base+184,4,[]⟩,⟨base+188,4,[]⟩]

theorem Armed.start (h : Armed base s t) (e : Entry os base s) :
    ∃ u, Path (win os) base t (copySetup base) u ∧ ForCopy base s u := by
  let z46 := t
  have code := h.data.stable.code e
  have pc46 : z46.pc = base+184 := h.pc
  have p46 := one (s:=z46) (k:=46) code (by decide) pc46 h.live (dec46 (win os))
    (op46_eq _ z46)
  let z47 := op46 z46
  have pc47 : z47.pc = base+188 := by
    change z46.pc+4 = _
    rw [pc46,BitVec.add_assoc];rfl
  have p47 := one (s:=z47) (k:=47) code (by decide) pc47 h.live (dec47 (win os))
    (op47_eq _ z47)
  let z48 := op47 z47
  refine ⟨z48,p46.trans p47,?_,h.live,h.sp,h.dst,h.data,h.src,h.dest,h.amount,?_,?_⟩
  · change z47.pc+(-20476) = _
    rw [pc47,copyPC,BitVec.sub_eq_add_neg,BitVec.add_assoc];rfl
  · change t.sp+368 = _
    rw [h.sp];exact workAdd s 368
  · change z47.pc+4 = _
    rw [pc47,BitVec.add_assoc];rfl

structure Packed (base : Address) (s : State) (m : Memory) : Prop where
  stable : Stable s m
  headers : Headers s m
  result : Staged (bottom s) 1792 (pointers base s) (count s) s.mem.read8 m.read8

structure AfterCopy (base : Address) (s t : State) (n : Nat) : Prop where
  pc : t.pc = base + BitVec.ofNat 64 n
  live : t.status = .Running
  sp : t.sp = work s
  dst : reg t 22 = reg s 1
  data : Packed base s t.mem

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


def copyLog (base : Address) (s : State) (src : Address) (k : Nat) :=
  expectedTrace (copyPC base) (spot s k) src (spot s 1776) 32

theorem ForCopy.run (h : ForCopy base s t) (e : Entry os base s) (g : Supply os base delta s) :
    ∃ u, Executes (copyPC base) (copyLog base s (tls s+616) 1488) t u ∧ AfterCopy base s u 192 := by
  have hi : 1488+32 ≤ 1792 := by decide
  have source := g.digestRead
  have sr : getSrc t = tls s+616 := h.src
  have ptr := h.ptr
  have pc := h.pc
  have extent : (tls s+616).toNat + 32 ≤ 2^64 := by
    have fit : (tls s).toNat+8168 ≤ 2^64 := e.buffers.tls.bound
    rw [e.digestNat];omega
  have img := h.data.stable.copy e
  have arg : getCount t = spot s 1776 := ptr
  have dst : getDst t = spot s 1488 := h.dest
  have read : t.mem.canRead (getCount t) 8 = true := by
    rw [arg];exact h.data.stable.read e (by decide)
  have len : (t.mem.read64 (getCount t)).toNat = 32 := by
    rw [arg,h.amount];rfl
  have perm : ∀ i j, i+j ≤ (t.mem.read64 (getCount t)).toNat →
      t.mem.canRead (Quic.Copy.address (getSrc t) i) j = true ∧
      t.mem.canWrite (Quic.Copy.address (getDst t) i) j = true := by
    rw [sr,dst,len]
    intro i j fit
    refine ⟨h.data.stable.keep.readable _ _ (source i j fit),?_⟩
    change t.mem.canWrite (atByte (atByte (bottom s) 1488) i) j = true
    rw [plus];exact h.data.stable.permit e (by omega)
  have sep : ∀ i, i < (t.mem.read64 (getCount t)).toNat → ∀ j, j < Quic.Copy.ARM64.words.length*4 →
      Quic.Copy.address (getDst t) i ≠ Quic.Copy.address (copyPC base) j := by
    rw [len,dst]
    intro i fit j hj eq
    have away := e.off.mp (e.copyFree j hj).1
    apply away
    change atByte (atByte (bottom s) 1488) i = offset (copyPC base) j at eq
    rw [← eq,plus];exact e.stack.absolute (by omega)
  have fit : (spot s 1488).toNat + 32 ≤ 2^64 := e.stack.segment (by omega) (by omega)
  have apart : Quic.Copy.Separated (spot s 1488) (tls s+616) 32 :=
    fun a hit => e.noDigest (e.buffers.stackMsg a hit)
  obtain ⟨u,run,_,live,rip,_,data,frame⟩ := Quic.Copy.ARM64.framedCall _ _ pc h.live img read perm sep
    (by rw [dst,len];exact fit) (by rw [sr,len];exact extent) (by rw [dst,sr,len];exact apart)
  obtain ⟨v,exec,cells⟩ := Quic.Copy.ARM64.cellsCall _ _ pc h.live img read perm sep
  obtain ⟨w,exec',rights,reads⟩ := Quic.Copy.ARM64.accessCall _ _ pc h.live img read perm sep
  have eq := uniqueCopy run exec rfl
  have eq' := uniqueCopy run exec' rfl
  subst v w
  rw [len,dst,sr,arg] at run
  rw [len,dst,sr] at data
  rw [len,dst] at cells
  have d : Changed s 1488 32 t.mem u.mem := by
    refine ⟨⟨fun _ no => (no trivial).elim,rights,reads⟩,?_⟩
    intro a outside
    apply cells
    rintro i hlt rfl
    exact outside (inside fit hlt)
  refine ⟨u,run,rip.trans h.lr,live,(congrArg State.sp frame.2).trans h.sp,?_,
    h.data.stable.next e d (by decide) (by decide) (by decide),
    h.data.headers.keep e d (by decide) (by decide) (by decide),
    staged e.buffers h.data.result ?_ ?_ (fun _ => d.delta.outside e.stack (by decide) (by decide))⟩
  · exact (frame.1 22 (by decide) (by decide) (by decide) (by decide)).trans h.dst
  · exact collect_eq (d.delta.payload e.stack (k:=1432) (by decide) (by decide) (by decide))
  · intro i hi'
    change u.mem.read8 (atByte (spot s 1488) i) = _
    rw [data,if_pos (show Quic.Copy.Inside (spot s 1488) 32 _ from inside fit hi')]
    have diff : (atByte (spot s 1488) i).toNat - (spot s 1488).toNat = i := by
      unfold spot
      rw [plus,e.stack.index (by omega),e.stack.index (by decide)]
      omega
    rw [diff];rfl

#print axioms ForCopy.run

end Quic.FinishedMac.ARM64
