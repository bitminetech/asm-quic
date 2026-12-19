import Proofs.QuicTPReadRISCV64LimitSites
import Proofs.QuicTPReadLimit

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

structure Scalar (a : Invocation) (s : RAMMachine) (key : Nat) (last : Address) (n : Varint) : Prop where
  args : IntegerArgs a s key last
  value : HasWord s 11 (BitVec.ofNat 64 n.val)

def limitFrom : LimitTest → Nat
  | .idle => 396
  | .udp => 406
  | .maxData => 424
  | .localStream => 434
  | .remoteStream => 444
  | .streams => 454
  | .uniStreams => 472
  | .exponent => 488
  | .delay => 504
  | .cidLimit => 528

def limitBranch : LimitTest → Nat
  | .idle => 398
  | .udp => 408
  | .maxData => 426
  | .localStream => 436
  | .remoteStream => 446
  | .streams => 456
  | .uniStreams => 474
  | .exponent => 490
  | .delay => 506
  | .cidLimit => 530

def limitHit : LimitTest → Nat
  | .idle => 402
  | .udp => 412
  | .maxData => 430
  | .localStream => 440
  | .remoteStream => 450
  | .streams => 460
  | .uniStreams => 478
  | .exponent => 494
  | .delay => 510
  | .cidLimit => 534

def limitNext : LimitTest → Nat
  | .idle => 406
  | .udp => 424
  | .maxData => 434
  | .localStream => 444
  | .remoteStream => 454
  | .streams => 472
  | .uniStreams => 488
  | .exponent => 504
  | .delay => 528
  | .cidLimit => 872

def limitDelta : LimitTest → Nat
  | .idle => 8
  | .udp => 16
  | .maxData => 8
  | .localStream => 8
  | .remoteStream => 8
  | .streams => 16
  | .uniStreams => 14
  | .exponent => 14
  | .delay => 22
  | .cidLimit => 342

def limitEvent (b : Buffers) (i : Nat) : Event :=
  ⟨address b.entry i,fetchWidth (address b.entry i) i,[]⟩

def limitLog (j : LimitTest) (b : Buffers) : List Event :=
  [limitEvent b (limitFrom j),limitEvent b (limitBranch j)]

theorem limitScope (j : LimitTest) (e : Loaded l a) : Scoped .linuxRV a.b (limitLog j a.b) := by
  have ok (d : Nat) (fit : d ≤ 530) : Scoped .linuxRV a.b [limitEvent a.b d] := by
    have fw : 0 < fetchWidth (address a.b.entry d) d ∧ fetchWidth (address a.b.entry d) d ≤ 4 := by
      unfold fetchWidth;split <;> decide
    exact .cons (e.geometry.observed (d := d) (by change d + _ ≤ 1088;omega) fw.1 noAccess) .empty
  exact Scoped.append (ok (limitFrom j) (by cases j <;> decide))
    (ok (limitBranch j) (by cases j <;> decide))

theorem limitCase (j : LimitTest) (e : Loaded l a) (c : Children RAMMachine)
    (h : LoopAt l a s (limitFrom j) cur wire q)
    (data : Scalar a s key last n) (known : key ≤ 16) :
    ∃ t, Route engine .linuxRV a.b c ((limitLog j a.b).map Observation.step) s t ∧
      LoopAt l a t (if key ≠ j.key then limitNext j else limitHit j) cur wire q ∧
      Scalar a t key last n := by
  have dec : (decodeAt (limitFrom j)).run s =
      .ok (.C_LI (BitVec.ofNat 6 j.key,.Regidx 5)) s := by
    have enabled := (e.controls _ h.pc.frame).2.1
    cases j with
    | idle => exact limitOpDecode0 s enabled
    | udp => exact limitOpDecode2 s enabled
    | maxData => exact limitOpDecode4 s enabled
    | localStream => exact limitOpDecode6 s enabled
    | remoteStream => exact limitOpDecode8 s enabled
    | streams => exact limitOpDecode10 s enabled
    | uniStreams => exact limitOpDecode12 s enabled
    | exponent => exact limitOpDecode14 s enabled
    | delay => exact limitOpDecode16 s enabled
    | cidLimit => exact limitOpDecode18 s enabled
  obtain ⟨r0,pc⟩ := one_addi e h.pc (src := 0) (dst := 5) (by cases j <;> decide +kernel)
    dec (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    0 rfl (BitVec.ofNat 12 j.key) (by cases j <;> rfl)
  rw [show (0 : Address) + sign_extend (m := 64) (BitVec.ofNat 12 j.key) = BitVec.ofNat 64 j.key
    by cases j <;> rfl] at r0 pc
  rw [show limitFrom j + instructionWidth (limitFrom j) = limitBranch j by cases j <;> rfl] at pc
  let u := regStep l.actualEntry (limitFrom j) s 5 (BitVec.ofNat 64 j.key)
  have k : LoopAt l a u (limitBranch j) cur wire q :=
    ⟨pc,h.sp.regKeep (by decide),h.conn.regKeep (by decide),
      h.cursor.regKeep (by decide),h.stop.regKeep (by decide),h.seen.regKeep (by decide),h.mem⟩
  have tag : HasWord u 22 (BitVec.ofNat 64 key) := data.args.tag.regKeep (by decide)
  have rhs : HasWord u 5 (BitVec.ofNat 64 j.key) := word_set (validReg _ (by decide)) _
  have dec' : (decodeAt (limitBranch j)).run u = .ok
      (.BTYPE (BitVec.ofNat 13 (limitDelta j),.Regidx 5,.Regidx 22,.BNE)) u := by
    have enabled := (e.controls _ k.pc.frame).2.2
    cases j with
    | idle => exact limitOpDecode1 u enabled
    | udp => exact limitOpDecode3 u enabled
    | maxData => exact limitOpDecode5 u enabled
    | localStream => exact limitOpDecode7 u enabled
    | remoteStream => exact limitOpDecode9 u enabled
    | streams => exact limitOpDecode11 u enabled
    | uniStreams => exact limitOpDecode13 u enabled
    | exponent => exact limitOpDecode15 u enabled
    | delay => exact limitOpDecode17 u enabled
    | cidLimit => exact limitOpDecode19 u enabled
  have runBranch := one_branch e k.pc (lhs := 22) (rhs := 5) (target := limitNext j)
    (by cases j <;> decide +kernel) dec' .ne (BitVec.ofNat 13 (limitDelta j)) _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) tag rhs rfl
    (by unfold address;rw [BitVec.add_assoc];cases j <;> rfl) (by cases j <;> decide)
  have path := r0.path.append runBranch.1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  have log : [observe (address l.actualEntry (limitFrom j)) (limitFrom j) s,
      observe (address l.actualEntry (limitBranch j)) (limitBranch j) u] = limitLog j a.b := by
    rw [← e.located.entry];cases j <;> rfl
  rw [log] at path
  have run := Route.block (c := c) path (limitScope j e)
  have cond : Quic.HeapFree.RISCV64.Condition.holds .ne (BitVec.ofNat 64 key)
      (BitVec.ofNat 64 j.key) = decide (key ≠ j.key) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq]
    exact j.compare known
  rw [cond] at run runBranch
  rw [show limitBranch j + instructionWidth (limitBranch j) = limitHit j
    by cases j <;> rfl] at runBranch
  by_cases miss : key ≠ j.key
  · simp only [decide_eq_true_eq,if_pos miss] at runBranch run ⊢
    exact ⟨_,run,k.jump runBranch.2,⟨⟨tag.jump,(data.args.finish.regKeep (by decide)).jump⟩,
      (data.value.regKeep (by decide)).jump⟩⟩
  · simp only [decide_eq_true_eq,if_neg miss] at runBranch run ⊢
    exact ⟨_,run,k.skip runBranch.2,⟨⟨tag.skip,(data.args.finish.regKeep (by decide)).skip⟩,
      (data.value.regKeep (by decide)).skip⟩⟩

end Quic.TPRead.RISCV64
