import Proofs.QuicOnEERISCV64StageALPN

noncomputable section
namespace Quic.OnEE.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnEE.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.TPRead (Wire)
open Quic.TPWrite.Registered (ByteWrite)
variable {q : Pending} {mark cur : Address} {payload xs : Wire} {i : Nat}

def roundLog (b : Buffers) (cur : Address) (i : Nat) : List Event :=
  [⟨address b.entry 252,fetchWidth (address b.entry 252) 252,[]⟩,
   ⟨address b.entry 256,fetchWidth (address b.entry 256) 256,[(.read,plus cur i,1)]⟩,
   ⟨address b.entry 260,fetchWidth (address b.entry 260) 260,[(.write,plus b.tls i,1)]⟩,
   ⟨address b.entry 264,fetchWidth (address b.entry 264) 264,[]⟩,
   ⟨address b.entry 266,fetchWidth (address b.entry 266) 266,[]⟩,
   ⟨address b.entry 268,fetchWidth (address b.entry 268) 268,[]⟩,
   ⟨address b.entry 270,fetchWidth (address b.entry 270) 270,[]⟩]

theorem roundScope (e : Loaded l a) (hi : i < 9)
    (read : inside a.b.input (plus cur i) 1) : Scoped .linuxRV a.b (roundLog a.b cur i) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 252)
    (by change 252 + _ ≤ 388;have := (fw 252).2;omega) (fw 252).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 256)
    (by change 256 + _ ≤ 388;have := (fw 256).2;omega) (fw 256).1 (singleAccess
      (x := (.read,plus cur i,1)) (show reads .linuxRV a.b (plus cur i) 1 from .inr (.inl read)))) ?_
  refine Scoped.cons (g.observed (d := 260)
    (by change 260 + _ ≤ 388;have := (fw 260).2;omega) (fw 260).1 (singleAccess
      (x := (.write,plus a.b.tls i,1))
      (show writes .linuxRV a.b (plus a.b.tls i) 1 from .inr (.inr (g.tls_byte hi).1)))) ?_
  refine Scoped.cons (g.observed (d := 264)
    (by change 264 + _ ≤ 388;have := (fw 264).2;omega) (fw 264).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 266)
    (by change 266 + _ ≤ 388;have := (fw 266).2;omega) (fw 266).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 268)
    (by change 268 + _ ≤ 388;have := (fw 268).2;omega) (fw 268).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 270)
    (by change 270 + _ ≤ 388;have := (fw 270).2;omega) (fw 270).1 noAccess) ?_
  exact .empty

structure CopiedByte (l : Load .linuxRV) (a : Invocation) (s : RAMMachine)
    (cur : Address) (payload xs : Wire) (q : Pending) (mark : Address) (i : Nat) : Prop where
  stage : Staging l a s 264 cur payload xs q mark (i+1)
  src : HasWord s 10 (plus cur i)
  dst : HasWord s 7 (plus a.b.tls i)
  left : HasWord s 5 (BitVec.ofNat 64 (9 - i))
  base : HasWord s 6 a.b.tls

theorem copyByte (e : Loaded l a) (c : Children RAMMachine)
    (h : CopyAt l a s cur payload xs q mark i) (hi : i < 9) :
    ∃ t, Route engine .linuxRV a.b c (((roundLog a.b cur i).take 3).map Observation.step) s t ∧
      CopiedByte l a t cur payload xs q mark i := by
  have st := h.stage
  have f := st.loop.scan.exit
  have idx : i < payload.length := by rw [st.size];exact hi
  obtain ⟨read,byte⟩ := st.input.payloadByte idx
  have ok := e.geometry.tls_byte hi
  have nz := remainingPositive hi
  have branch := one_branch e f.pc (lhs := 5) (rhs := 0) (target := 272)
    (by decide +kernel) (inst252 s (e.controls _ f.pc.frame).2.2) .eq 20 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) h.left rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,if_neg nz] at branch
  let u := skipStep l.actualEntry 252 s
  have p1 : At (a := a) l u 256 := branch.2
  obtain ⟨r1,p2⟩ := one_load1 e p1 (src := 10) (dst := 28)
    (by decide +kernel) (inst256 u (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h.src.skip 0 rfl (plus cur i)
    (by change plus cur i + 0#64 = _;simp) ⟨by decide,Nat.mod_one _,.inr (.inl read)⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have data : mappedBytes (mapping a u) (plus cur i) 1 = payload[i].toBitVec := by
    rw [readByte,show bytes a u = bytes a s from bytes_mem_congr rfl,byte]
  rw [data] at r1 p2
  let v := regStep l.actualEntry 256 u 28 (payload[i].toBitVec.zeroExtend 64)
  change At (a := a) l v 260 at p2
  have value : HasWord v 28 (payload[i].toBitVec.zeroExtend 64) := word_set (validReg _ (by decide)) _
  have dst : HasWord v 7 (plus a.b.tls i) := h.dst.skip.regKeep (by decide)
  have ok2 : canWrite a.b (plus a.b.tls i) 1 :=
    ⟨by decide,Nat.mod_one _,.inr (.inr ok.1)⟩
  obtain ⟨r2,p3⟩ := one_store1 e p2 (base := 7) (src := 28)
    (by decide +kernel) (inst260 v (e.controls _ p2.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _
    (plus a.b.tls i) dst value 0 rfl (by change plus a.b.tls i + 0#64 = _;simp) ok2 (Nat.mod_one _)
  have trunc : (payload[i].toBitVec.zeroExtend 64).setWidth (8*1) = payload[i].toBitVec := by simp
  rw [trunc] at r2 p3
  let t := storeStep l.actualEntry 260 v (a.physical (plus a.b.tls i)) 1 payload[i].toBitVec
  change At (a := a) l t 264 at p3
  have wrote : ByteWrite (bytes a s) (bytes a t) (plus a.b.tls i) payload[i] := by
    rw [show bytes a s = bytes a v from bytes_mem_congr rfl]
    exact storeOctet (s := v) e 260 ok2 (subvalid e.geometry.alpn ok.1) payload[i]
  have events :
      [observe (address l.actualEntry 252) 252 s,observe (address l.actualEntry 256) 256 u,
       observe (address l.actualEntry 260) 260 v] = (roundLog a.b cur i).take 3 := by
    have fromReg : reg u .x10 = plus cur i := reg10 h.src.skip
    have toReg : reg v .x7 = plus a.b.tls i := by
      change v.regs.get? .x7 = some (plus a.b.tls i) at dst
      simp [reg,dst]
    unfold roundLog
    rw [e.located.entry,← fromReg,← toReg];rfl
  have path := branch.1.path.append (r1.path.append r2.path)
  change Path engine .linuxRV a.b [_,_,_] s t at path
  rw [events] at path
  have scope : Scoped .linuxRV a.b ((roundLog a.b cur i).take 3) :=
    fun ev he => roundScope e hi read ev (List.mem_of_mem_take he)
  obtain ⟨change,count⟩ := stepScratch e.geometry hi wrote st.count
  have keep {j : Nat} {val : Address} (ne : xreg j ≠ xreg 28) (before : HasWord s j val) :
      HasWord t j val := by
    apply HasWord.storeKeep
    exact before.skip.regKeep ne
  have done := loopChange (t := t) e st.loop change p3 (by
    intro j val hj prior
    apply keep _ prior
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  exact ⟨_,.block path scope,⟨done,st.input.preserved e.geometry change.kept,st.size,count,
    st.copied.next e.geometry st.size idx wrote⟩,keep (by decide) h.src,keep (by decide) h.dst,
    keep (by decide) h.left,keep (by decide) h.base⟩

end Quic.OnEE.RISCV64
