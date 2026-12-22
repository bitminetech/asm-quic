import Proofs.QuicInitialDeriveARM64CID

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


def cidArgsLog (base : Address) : List Event :=
  [⟨base+212,4,[]⟩,⟨base+216,4,[]⟩,⟨base+220,4,[]⟩]

theorem cidArgs (e : Entry os base s) (h : At base s t 212) :
    ∃ u, Path (win os) base t (cidArgsLog base) u ∧
      Setup base s u (reg s 1+8) 224 1576 (count s) ∧ u.mem = t.mem := by
  have code := h.fixed.code e
  have pc53 : t.pc = base+212 := h.pc
  have p53 := one (s:=t) (k:=53) code (by decide) pc53 h.live (dec53 (win os)) (op53_eq _ t)
  let z54 := op53 t
  have pc54 : z54.pc = base+216 := by
    change t.pc+4 = _
    rw [pc53,BitVec.add_assoc];rfl
  have p54 := one (s:=z54) (k:=54) code (by decide) pc54 h.live (dec54 (win os)) (op54_eq _ z54)
  let z55 := op54 z54
  have pc55 : z55.pc = base+220 := by
    change z54.pc+4 = _
    rw [pc54,BitVec.add_assoc];rfl
  have p55 := one (s:=z55) (k:=55) code (by decide) pc55 h.live (dec55 (win os)) (op55_eq _ z55)
  let z56 := op55 z55
  have pc56 : z56.pc = base+224 := by
    change z55.pc+4 = _
    rw [pc55,BitVec.add_assoc];rfl
  refine ⟨z56,p53.trans (p54.trans p55),⟨⟨pc56,h.live,h.sp,h.size,h.dst,h.cid,h.fixed⟩,?_,?_,?_⟩,rfl⟩
  · change reg t 19+8 = _
    rw [h.cid]
  · change t.sp+72 = _
    rw [h.sp];exact workAdd s 72
  · change reg t 21 = _
    rw [h.size,count,BitVec.ofNat_toNat]
    simp

variable {z0 : State}

def beforeCID (base : Address) (s : State) :=
  saltReloadLog base s ++ (cidHeaderLog base s ++ (cidArgsLog base ++ (cidCountLog base s ++ (cidAlignLog base ++ cidSetup base))))

theorem cidCall (e : Entry os base s) (atSalt : At base s z0 124)
    (salt0 : Staged z0.mem.read64 z0.mem.read8 (spot s 1504) salt) :
    ∃ t u, Path (win os) base z0 (beforeCID base s) t ∧
      Quic.Copy.ARM64.Executes (copyPC base) (copyLog base s (reg s 1+8) 1576 (count s)) t u ∧
      At base s u 256 ∧ Staged u.mem.read64 u.mem.read8 (spot s 1504) salt ∧
      Staged u.mem.read64 u.mem.read8 (spot s 1552) (input (pointers base s) (count s) s.mem.read8) := by
  obtain ⟨v0,back,av,mv⟩ := saltReload e atSalt
  rw [← mv] at salt0
  obtain ⟨a,path,ha,sa,header⟩ := cidHeader e av salt0
  have al : (reg s 1+8).toNat%8 = 0 := by
    have mod := e.cidAligned
    rw [BitVec.toNat_add]
    change ((reg s 1).toNat+8)%(2^64)%8 = 0
    omega
  have size := e.length
  obtain ⟨b,q,hb,mb⟩ := cidArgs e ha
  obtain ⟨c,r,hc,d1,d2⟩ := hb.cidCount e
  obtain ⟨f,w,hf,mf⟩ := cidBranch e hc (pair e (by decide) (by decide) al)
  obtain ⟨t,z,h,mt⟩ := hf.cidStart e
  have read : Readable s.mem (reg s 1+8) (count s) := by
    intro i j fit
    change s.mem.canRead (atByte (atByte (reg s 1) 8) i) j = true
    rw [plus]
    exact e.cidRead (8+i) j (by omega)
  obtain ⟨u,call,atU,d,bytes⟩ := h.run e (e.buffers.id size) read (by decide) (by omega)
  rw [← mb] at header
  have hd := headerKept e d1 (by decide) (by decide) (by decide) header
  have hd' := headerKept e d2 (by decide) (by decide) (by decide) hd
  rw [← mf,← mt] at hd'
  rw [← mb] at sa
  have sc := saltKept e d2 (by decide) (by decide) (saltKept e d1 (by decide) (by decide) sa)
  rw [← mf,← mt] at sc
  refine ⟨t,u,back.trans (path.trans (q.trans (r.trans (w.trans z)))),call,atU,
    saltKept e d (by decide) (by omega) sc,Staged.fromCopy
    (headerKept e d (by decide) (by decide) (.inr (by decide)) hd') ?_ (show Quic.ExpandLabel.collect s.mem.read8 (reg s 1+8) (count s) = _ from rfl)⟩
  intro j hj
  rw [← plus _ 24 j,show atByte (spot s 1552) 24 = spot s 1576 from plus _ _ _]
  exact bytes j hj

#print axioms cidCall
end Quic.InitialDerive.ARM64
