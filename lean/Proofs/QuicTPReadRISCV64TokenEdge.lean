import Proofs.QuicTPReadRISCV64TokenBranch
import Proofs.QuicTPReadTokenByte

noncomputable section
namespace Quic.TPRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPRead.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

def tokenByteLog (b : Buffers) (cur : Address) (i : Nat) : List Event :=
  [⟨address b.entry 688,fetchWidth (address b.entry 688) 688,[]⟩,
   ⟨address b.entry 690,fetchWidth (address b.entry 690) 690,[(.read,relativeAddress cur i,1)]⟩,
   ⟨address b.entry 694,fetchWidth (address b.entry 694) 694,[(.write,relativeAddress (tokenBase .linuxRV b) i,1)]⟩,
   ⟨address b.entry 698,fetchWidth (address b.entry 698) 698,[]⟩,
   ⟨address b.entry 700,fetchWidth (address b.entry 700) 700,[]⟩,
   ⟨address b.entry 702,fetchWidth (address b.entry 702) 702,[]⟩,
   ⟨address b.entry 704,fetchWidth (address b.entry 704) 704,[]⟩]

theorem tokenByteScope (e : Loaded l a) (seg : Segment a.b m cur last v)
    (sz : v.length = 16) (hi : i < v.length) :
    Scoped .linuxRV a.b (tokenByteLog a.b cur i) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 688)
    (by change 688 + _ ≤ 1088;have := (fw 688).2;omega) (fw 688).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 690)
    (by change 690 + _ ≤ 1088;have := (fw 690).2;omega) (fw 690).1 (singleAccess
      (x := (.read,relativeAddress cur i,1))
      (show reads .linuxRV a.b (relativeAddress cur i) 1 from seg.cidAccess hi))) ?_
  refine Scoped.cons (g.observed (d := 694)
    (by change 694 + _ ≤ 1088;have := (fw 694).2;omega) (fw 694).1 (singleAccess
      (x := (.write,relativeAddress (tokenBase .linuxRV a.b) i,1))
      (show writes .linuxRV a.b (relativeAddress (tokenBase .linuxRV a.b) i) 1 from
        .inr (g.tokenByte (i := i) (by omega)).2.1))) ?_
  refine Scoped.cons (g.observed (d := 698)
    (by change 698 + _ ≤ 1088;have := (fw 698).2;omega) (fw 698).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 700)
    (by change 700 + _ ≤ 1088;have := (fw 700).2;omega) (fw 700).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 702)
    (by change 702 + _ ≤ 1088;have := (fw 702).2;omega) (fw 702).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 704)
    (by change 704 + _ ≤ 1088;have := (fw 704).2;omega) (fw 704).1 noAccess) ?_
  exact .empty

theorem tokenStoreByte (e : Loaded l a) (hi : i < v.length) (sz : v.length = 16) (off : Nat) :
    let dst := relativeAddress (tokenBase .linuxRV a.b) i
    ∀ x : Address, bytes a (storeStep l.actualEntry off s (a.physical dst) 1 v[i].toBitVec) x.toNat =
      if x = dst then v[i] else bytes a s x.toNat := by
  intro dst
  have acc := (e.geometry.tokenByte (i := i) (by omega)).2.1
  have fit : dst.toNat + 1 ≤ 2^64 := subvalid e.geometry.scratch acc
  have ok : canWrite a.b dst 1 := ⟨by decide,by omega,.inr acc⟩
  have eq : bytes a (storeStep l.actualEntry off s (a.physical dst) 1 v[i].toBitVec) =
      bytes a (patch s (a.physical dst) 1 v[i].toBitVec) := bytes_mem_congr rfl
  rw [eq,store_bytes e fit ok]
  intro x
  by_cases same : x = dst
  · subst x
    unfold Quic.HeapAlloc.Write.apply
    dsimp only
    rw [if_pos (by omega),if_pos rfl,Nat.sub_self,toLE_shift 1 8 _ 0 (by decide)]
    simp
  · have ne : x.toNat ≠ dst.toNat := fun eq => same (BitVec.eq_of_toNat_eq eq)
    simp only [Quic.HeapAlloc.Write.apply,if_neg same,if_neg (show ¬ (dst.toNat ≤ x.toNat ∧ x.toNat < dst.toNat + 1) by omega)]


structure ByteStored (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (cur last : Address)
    (wire v : Wire) (q : Pending) (i : Nat) : Prop where
  mark : MarkedAt l a s 698 cur wire q 2
  finish : HasWord s 24 last
  src : HasWord s 11 (relativeAddress cur i)
  dst : HasWord s 10 (relativeAddress (tokenBase .linuxRV a.b) i)
  count : HasWord s 12 (BitVec.ofNat 64 (16 - i))
  filled : TokenPrefix .linuxRV a.b (bytes a s) v (i+1)

theorem tokenLoadStore (e : Loaded l a) (seg : Segment a.b (bytes a a.initial) cur last v)
    (sz : v.length = 16) (fresh : 2 ∉ q.seen) (hi : i < 16)
    (h : ByteTokenAt l a s cur last wire v q i) :
    ∃ t, Path engine .linuxRV a.b ((tokenByteLog a.b cur i).take 3) s t ∧
      ByteStored l a t cur last wire v q i := by
  have g := e.geometry
  have bound : i < v.length := by omega
  have m := h.mark
  have test := one_branch e m.pc (lhs := 12) (rhs := 0) (target := 706) (by decide +kernel)
    (tokenMoveDecode16 s (e.controls _ m.pc.frame).2.1) .eq 18 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) h.count rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have nz : BitVec.ofNat 64 (16 - i) ≠ 0 := by
    rw [ne_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    simp;omega
  have flag : Quic.HeapFree.RISCV64.Condition.holds .eq (BitVec.ofNat 64 (16 - i)) 0 = false := by
    simp [Quic.HeapFree.RISCV64.Condition.holds];exact nz
  simp only [flag,Bool.false_eq_true,if_false] at test
  let y := skipStep l.actualEntry 688 s
  have p0 : At (a := a) l y 690 := test.2
  have here : Segment a.b (bytes a y) cur last v := m.mem.words.segment g seg
  let src := relativeAddress cur i
  let dst := relativeAddress (tokenBase .linuxRV a.b) i
  have data : HasWord y 11 src := h.src.skip
  obtain ⟨r0,p1⟩ := one_load1 e p0 (src := 11) (dst := 15) (by decide +kernel)
    (tokenMoveDecode17 y (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ data 0 rfl src
    (by change src + 0#64 = _;simp)
    ⟨by decide,by omega,.inr (.inl (here.atIndex bound).1)⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have read : mappedBytes (mapping a y) src 1 = v[i].toBitVec :=
    (readByte a y src).trans (congrArg UInt8.toBitVec (here.atIndex bound).2)
  rw [read] at p1 r0
  let val := v[i].toBitVec.zeroExtend 64
  let u := regStep l.actualEntry 690 y 15 val
  change At (a := a) l u 694 at p1
  have dest : HasWord u 10 dst := h.dst.skip.regKeep (by decide)
  have word : HasWord u 15 val := word_set (validReg _ (by decide)) _
  have acc := (g.tokenByte hi).2.1
  obtain ⟨r1,p2⟩ := one_store1 e p1 (base := 10) (src := 15) (by decide +kernel)
    (tokenMoveDecode18 u (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ dst dest word 0 rfl
    (by change dst + 0#64 = _;simp) ⟨by decide,by omega,.inr acc⟩ (by omega)
  have trunc : val.setWidth (8*1) = v[i].toBitVec := by simp [val]
  rw [trunc] at p2 r1
  let t := storeStep l.actualEntry 694 u (a.physical dst) 1 v[i].toBitVec
  change At (a := a) l t 698 at p2
  have apart : TokenFree .linuxRV (saved a.initial) := by
    intro j hj
    simp [saved] at hj
    change j+8 ≤ 176+72 ∨ 176+88 ≤ j
    omega
  obtain ⟨mem,pre,_⟩ := m.mem.tokenByte (t := bytes a t) g fresh apart sz bound h.filled
    (tokenStoreByte (s := u) e bound sz 694)
  have log0 : reg y .x11 = relativeAddress cur i := by
    change y.regs.get? .x11 = some src at data
    simp [reg,data,src]
  have log1 : reg u .x10 = relativeAddress (tokenBase .linuxRV a.b) i := by
    change u.regs.get? .x10 = some dst at dest
    simp [reg,dest,dst]
  have path := test.1.path.append (r0.path.append r1.path)
  have log : [observe (address l.actualEntry 688) 688 s,observe (address l.actualEntry 690) 690 y,
      observe (address l.actualEntry 694) 694 u] = (tokenByteLog a.b cur i).take 3 := by
    unfold tokenByteLog
    rw [e.located.entry,← log0,← log1];rfl
  refine ⟨t,by rw [← log];exact path,⟨p2,?_,?_,?_,?_,?_,mem⟩,?_,?_,?_,?_,pre⟩
  all_goals apply HasWord.storeKeep;apply HasWord.regKeep _ (by decide);apply HasWord.skip
  all_goals first | exact m.sp | exact m.conn | exact m.cursor | exact m.stop | exact m.seen | exact h.src | exact h.dst | exact h.count | exact h.finish

end Quic.TPRead.RISCV64
