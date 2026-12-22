import Proofs.QuicInitialDeriveARM64Count

namespace Quic.InitialDerive.ARM64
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


def saltArgsLog (base : Address) : List Event :=
  [⟨base+80,4,[]⟩,⟨base+84,4,[]⟩,⟨base+88,4,[]⟩]

theorem saltArgs (e : Entry os base s) (h : At base s t 80) :
    ∃ u, Path (win os) base t (saltArgsLog base) u ∧
      Setup base s u (base+4472) 92 1528 20 ∧ u.mem = t.mem := by
  have code := h.fixed.code e
  have pc20 : t.pc = base+80 := h.pc
  have p20 := one (s:=t) (k:=20) code (by decide) pc20 h.live (dec20 (win os)) (op20_eq _ t)
  let z21 := op20 t
  have pc21 : z21.pc = base+84 := by
    change t.pc+4 = _
    rw [pc20,BitVec.add_assoc];rfl
  have p21 := one (s:=z21) (k:=21) code (by decide) pc21 h.live (dec21 (win os)) (op21_eq _ z21)
  let z22 := op21 z21
  have pc22 : z22.pc = base+88 := by
    change z21.pc+4 = _
    rw [pc21,BitVec.add_assoc];rfl
  have p22 := one (s:=z22) (k:=22) code (by decide) pc22 h.live (dec22 (win os)) (op22_eq _ z22)
  let z23 := op22 z22
  have pc23 : z23.pc = base+92 := by
    change z22.pc+4 = _
    rw [pc22,BitVec.add_assoc];rfl
  refine ⟨z23,p20.trans (p21.trans p22),⟨⟨pc23,h.live,h.sp,h.size,h.dst,h.cid,h.fixed⟩,?_,?_,rfl⟩,rfl⟩
  · change z21.pc+4388 = _
    rw [pc21,BitVec.add_assoc];rfl
  · change t.sp+24 = _
    rw [h.sp];exact workAdd s 24

theorem mask (z : Address) (h : z.toNat % 8 = 0) : z &&& 7#64 = 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change z.toNat &&& (2^3-1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact h

theorem pair (e : Entry os base s) (lo : k < 1904) (al : k%8 = 0) (ok : src.toNat%8 = 0) :
    (spot s k ||| src) &&& 7#64 = 0 := by
  rw [BitVec.and_or_distrib_right,mask _ ok,mask _ (e.stack.mod8 lo al)]
  rfl

def beforeSalt (base : Address) (s : State) :=
  initLog base s ++ (saltArgsLog base ++ (saltCountLog base s ++ (saltAlignLog base ++ saltSetup base)))

theorem saltCall (e : Entry os base s) :
    ∃ t u, Path (win os) base s (beforeSalt base s) t ∧
      Quic.Copy.ARM64.Executes (copyPC base) (copyLog base s (base+4472) 1528 20) t u ∧
      At base s u 124 ∧ Staged u.mem.read64 u.mem.read8 (spot s 1504) salt := by
  obtain ⟨a,path,ha,header⟩ := initSalt e
  obtain ⟨b,q,hb,mb⟩ := saltArgs e ha
  obtain ⟨c,r,hc,d1,d2⟩ := hb.saltCount e
  obtain ⟨f,w,hf,mf⟩ := saltBranch e hc (pair e (by decide) (by decide) e.poolAligned)
  obtain ⟨t,z,h,mt⟩ := hf.saltStart e
  have span : Quic.ExpandLabel.Span (bottom s) 1904 (base+4472) 20 :=
    ⟨Nat.le_trans (Nat.add_le_add_left (by decide : 20 ≤ 60) _) e.buffers.pool.bound,
      fun a hi => e.buffers.pool.apart _ ⟨hi.1,Nat.lt_of_lt_of_le hi.2
        (Nat.add_le_add_left (by decide : 20 ≤ 60) _)⟩⟩
  obtain ⟨u,call,atU,d,bytes⟩ := h.run e span
    (fun i j fit => e.poolRead i j (by omega)) (by decide) (by decide)
  rw [← mb] at header
  have hd := headerKept e d1 (by decide) (by decide) (by decide) header
  have hd' := headerKept e d2 (by decide) (by decide) (by decide) hd
  rw [← mf,← mt] at hd'
  refine ⟨t,u,path.trans (q.trans (r.trans (w.trans z))),call,atU,Staged.fromCopy
    (headerKept e d (by decide) (by decide) (by decide) hd') ?_ (saltBytes e.literal)⟩
  intro j hj
  rw [← plus _ 24 j,show atByte (spot s 1504) 24 = spot s 1528 from plus _ _ _]
  exact bytes j hj

#print axioms saltCall
end Quic.InitialDerive.ARM64
