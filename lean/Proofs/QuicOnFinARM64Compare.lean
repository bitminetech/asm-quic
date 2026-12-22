import Proofs.QuicOnFinARM64Loop
import Proofs.QuicEqualARM64
namespace Quic.OnFin.ARM64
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


open Quic.FinishedMac (Outside)
open Quic.ExpandLabel (collect collect_eq)

structure Compare (base : Address) (s t : State) : Prop where
  pc : t.pc = equalPC base
  live : t.status = .Running
  sp : t.sp = work s
  wire : Quic.Equal.ARM64.getA t = work s+32
  mac : Quic.Equal.ARM64.getB t = work s
  size : Quic.Equal.ARM64.getCount t = work s+64
  dst : Quic.Equal.ARM64.getOutput t = work s+72
  link : t.readReg64 .lr = base+140
  count32 : t.mem.read64 (Quic.Equal.ARM64.getCount t) = 32
  clean : Clean s t.mem
  result : mask (Quic.Equal.reference t.mem.read8 (Quic.Equal.ARM64.getA t) (Quic.Equal.ARM64.getB t) 32).2 =
    status (pointers base s) (count s) s.mem.read8

theorem countWord (e : Entry os base s) (r : Ready base s t 32)
    (ok : Quic.OnFin.length (pointers base s) = 32) :
    mask (Quic.Equal.reference (t.mem.write64 (work s+64) 32).read8 (work s+32) (work s) 32).2 =
    status (pointers base s) (count s) s.mem.read8 := by
  have loc : (work s+64).toNat = (bottom s).toNat+1792+64 := workIndex e (i:=64) (by decide)
  have fit : (work s+64).toNat + 8 ≤ 2^64 := by have := e.stack.fits;omega
  have h := writeFrame t.mem _ 32 fit
  apply checked ok
  · apply collect_eq
    intro j hj
    refine (h _ ?_).trans (r.copied j hj)
    rw [within,loc,wireIndex e hj];omega
  · refine (collect_eq ?_).trans r.mac
    intro j hj
    apply h
    rw [within,loc,workIndex e (by omega)];omega

def prepareLog (base sp : Address) : List Event :=
  [⟨base+112,4,[]⟩,⟨base+116,4,[]⟩,⟨base+120,4,[]⟩,⟨base+124,4,[(.write,sp+64,8)]⟩,
   ⟨base+128,4,[]⟩,⟨base+132,4,[]⟩,⟨base+136,4,[]⟩]

theorem prepare (e : Entry os base s) (r : Ready base s t 32)
    (ok : Quic.OnFin.length (pointers base s) = 32) :
    ∃ u, Path base t (prepareLog base (work s)) u ∧ Compare base s u := by
  let z28 := t
  have pc28 : z28.pc = base+112 := r.pc
  have code := r.clean.stable.code e
  have al := workAlign e r.sp
  have write : t.mem.canWrite (t.sp+64) 8 = true := by
    rw [r.sp]
    exact grantW r.clean.stable.keep e (i:=64) (by decide)
  have p28 := one (s:=z28) (k:=28) code (by decide) pc28 r.live dec28
    (op28_eq _ z28)
  let z29 := op28 z28
  have pc29 : z29.pc = base+116 := by
    change z28.pc+4 = _
    rw [pc28,BitVec.add_assoc];rfl
  have p29 := one (s:=z29) (k:=29) code (by decide) pc29 r.live dec29
    (op29_eq _ z29)
  let z30 := op29 z29
  have pc30 : z30.pc = base+120 := by
    change z29.pc+4 = _
    rw [pc29,BitVec.add_assoc];rfl
  have p30 := one (s:=z30) (k:=30) code (by decide) pc30 r.live dec30
    (op30_eq _ z30)
  let z31 := op30 z30
  have pc31 : z31.pc = base+124 := by
    change z30.pc+4 = _
    rw [pc30,BitVec.add_assoc];rfl
  have p31 := one (s:=z31) (k:=31) code (by decide) pc31 r.live dec31
    (op31_eq _ z31 al write)
  let z32 := op31 z31
  have pc32 : z32.pc = base+128 := by
    change z31.pc+4 = _
    rw [pc31,BitVec.add_assoc];rfl
  have mem : z32.mem = t.mem.write64 (work s+64) 32 := by
    change t.mem.write64 (t.sp+64) 32 = _
    rw [r.sp]
  have clean : Clean s z32.mem := by
    rw [mem]
    exact r.clean.word e _ _ (i:=64) rfl (by decide)
  have next := clean.stable.code e
  have p32 := one (s:=z32) (k:=32) next (by decide) pc32 r.live dec32
    (op32_eq _ z32)
  let z33 := op32 z32
  have pc33 : z33.pc = base+132 := by
    change z32.pc+4 = _
    rw [pc32,BitVec.add_assoc];rfl
  have p33 := one (s:=z33) (k:=33) next (by decide) pc33 r.live dec33
    (op33_eq _ z33)
  let z34 := op33 z33
  have pc34 : z34.pc = base+136 := by
    change z33.pc+4 = _
    rw [pc33,BitVec.add_assoc];rfl
  have p34 := one (s:=z34) (k:=34) next (by decide) pc34 r.live dec34
    (op34_eq _ z34)
  let u := op34 z34
  have path := p28.trans (p29.trans (p30.trans (p31.trans (p32.trans (p33.trans p34)))))
  change Path base t (prepareLog base t.sp) u at path
  rw [r.sp] at path
  have wire : Quic.Equal.ARM64.getA u = work s+32 := congrArg (· + 32) r.sp
  have countAt : Quic.Equal.ARM64.getCount u = work s+64 := congrArg (· + 64) r.sp
  have mac : Quic.Equal.ARM64.getB u = work s := r.output
  have m : u.mem = t.mem.write64 (work s+64) 32 := mem
  refine ⟨u,path,?_,r.live,r.sp,wire,mac,countAt,congrArg (· + 72) r.sp,?_,?_,clean,?_⟩
  · change z34.pc+(-31912) = _
    rw [pc34,BitVec.add_assoc,equalPC,BitVec.sub_eq_add_neg];rfl
  · change z34.pc+4 = _
    rw [pc34,BitVec.add_assoc];rfl
  · rw [countAt,m,word_roundtrip]
  · rw [wire,mac,m]
    exact countWord e r ok

theorem Compare.entry (h : Compare base s t) (e : Entry os base s) (r : Supply os base delta s) :
    Quic.Equal.ARM64.Entry (equalPC base) t := by
  have st := h.clean.stable
  refine ⟨h.pc,h.live,r.eqLoaded t.mem st.keep.perm (fun _ => st.clearRead e),?_,?_,?_,?_,?_⟩
  · rw [h.size]
    exact grantR st.keep e (i:=64) (by decide)
  · rw [h.count32,h.wire]
    intro i hi
    change i < 32 at hi
    change t.mem.canRead (atByte (atByte (work s) 32) i) 1 = true
    rw [plus]
    exact grantR st.keep e (i:=32+i) (by omega)
  · rw [h.count32,h.mac]
    intro i hi
    change i < 32 at hi
    exact grantR st.keep e (i:=i) (by omega)
  · rw [h.dst]
    exact grantW st.keep e (i:=72) (by decide)
  · intro i hi j hj eq
    rw [h.dst] at eq
    apply e.off.mp (r.eqFree j hj).1
    change within (bottom s) 1968 (Quic.Equal.address (equalPC base) j)
    rw [← eq]
    change within (bottom s) 1968 (atByte (atByte (work s) 72) i)
    rw [plus,within,workIndex e (by omega)]
    omega

end Quic.OnFin.ARM64
