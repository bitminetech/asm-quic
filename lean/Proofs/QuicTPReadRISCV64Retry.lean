import Proofs.QuicTPReadRISCV64RetrySites
import Proofs.QuicTPReadRetryFlag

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

open Quic.HeapAlloc (readLE)

def retryFlagLog (b : Buffers) : List Event :=
  [⟨address b.entry 796,fetchWidth (address b.entry 796) 796,[(.read,b.connection+72,8)]⟩,
   ⟨address b.entry 800,fetchWidth (address b.entry 800) 800,[]⟩,
   ⟨address b.entry 802,fetchWidth (address b.entry 802) 802,[]⟩,
   ⟨address b.entry 804,fetchWidth (address b.entry 804) 804,[]⟩,
   ⟨address b.entry 808,fetchWidth (address b.entry 808) 808,[]⟩]

theorem retryFlagScope (e : Loaded l a) : Scoped .linuxRV a.b (retryFlagLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 796)
    (by change 796 + _ ≤ 1088;have := (fw 796).2;omega) (fw 796).1 (singleAccess
      (x := (.read,a.b.connection+72,8))
      (show reads .linuxRV a.b (a.b.connection+72) 8 from
        .inl (g.connectionRead (d := 72) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 800)
    (by change 800 + _ ≤ 1088;have := (fw 800).2;omega) (fw 800).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 802)
    (by change 802 + _ ≤ 1088;have := (fw 802).2;omega) (fw 802).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 804)
    (by change 804 + _ ≤ 1088;have := (fw 804).2;omega) (fw 804).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 808)
    (by change 808 + _ ≤ 1088;have := (fw 808).2;omega) (fw 808).1 noAccess) ?_
  exact .empty

theorem retryFlagCheck (e : Loaded l a) (c : Children RAMMachine)
    (h : MarkedAt l a s 796 cur wire q key)
    (args : Payload a s cur id n) :
    ∃ t, Route engine .linuxRV a.b c ((retryFlagLog a.b).map Observation.step) s t ∧
      MarkedAt l a t (if (context (view (bytes a a.initial) a.b.connection)).retried = false then 1054 else 812) cur wire q key ∧
      Payload a t cur id n := by
  have g := e.geometry
  obtain ⟨r0,p1⟩ := one_load8 e h.pc (src := 9) (dst := 5) (by decide +kernel)
    (retryOpDecode0 s (e.controls _ h.pc.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h.conn 72 rfl
    (a.b.connection+72) rfl
    ⟨by decide,g.connectionAligned (d := 72) (by decide) (by decide),
      .inl (g.connectionRead (d := 72) (by decide))⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [mappedWord (show (a.b.connection+72).toNat+8 ≤ 2^64 from g.connectionFit (d := 72) (by decide)) rfl,show wordAt (bytes a s) (a.b.connection+72) = BitVec.ofNat 64 (readLE (view (bytes a a.initial) a.b.connection) 72 8) from h.mem.connectionWord g (d := 72) (by decide)] at r0 p1
  let flags := BitVec.ofNat 64 (readLE (view (bytes a a.initial) a.b.connection) 72 8)
  let u := regStep l.actualEntry 796 s 5 flags
  change At (a := a) l u 800 at p1
  have val : HasWord u 5 flags := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_reg e p1 (n := 31) (by decide +kernel)
    (retryOpDecode1 u (e.controls _ p1.frame).2.1) (validReg _ (by decide)) 1
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  let w := regStep l.actualEntry 800 u 31 1
  change At (a := a) l w 802 at p2
  have one : HasWord w 31 1 := word_set (validReg _ (by decide)) _
  obtain ⟨r2,p3⟩ := one_slli e p2 (src := 31) (dst := 31) (by decide +kernel)
    (retryOpDecode2 w (e.controls _ p2.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 1 one 11 rfl
  let v := regStep l.actualEntry 802 w 31 2048
  change At (a := a) l v 804 at p3
  have factor : HasWord v 31 2048 := word_set (validReg _ (by decide)) _
  have live : HasWord v 5 flags := (val.regKeep (dst := 31) (by decide)).regKeep (by decide)
  obtain ⟨r3,p4⟩ := one_and e p3 (s := v) (lhs := 5) (rhs := 31) (dst := 5) (by decide +kernel)
    (retryOpDecode3 v (e.controls _ p3.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ live factor rfl
  let y := regStep l.actualEntry 804 v 5 (flags &&& 2048)
  change At (a := a) l y 808 at p4
  have result : HasWord y 5 (flags &&& 2048) := word_set (validReg _ (by decide)) _
  obtain ⟨r4,p5⟩ := one_branch e p4 (lhs := 5) (rhs := 0) (target := 1054)
    (by decide +kernel) (retryOpDecode4 y (e.controls _ p4.frame).2.2) .eq 246 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) result rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have conn : reg s .x9 = a.b.connection := by
    have conn := h.conn
    change s.regs.get? .x9 = some a.b.connection at conn
    simp [reg,conn]
  have log : [observe (address l.actualEntry 796) 796 s,
      observe (address l.actualEntry 800) 800 u,
      observe (address l.actualEntry 802) 802 w,
      observe (address l.actualEntry 804) 804 v,
      observe (address l.actualEntry 808) 808 y] = retryFlagLog a.b := by
    rw [← e.located.entry]
    change ([⟨address a.b.entry 796,fetchWidth (address a.b.entry 796) 796,[(.read,reg s .x9+72,8)]⟩,
      ⟨address a.b.entry 800,fetchWidth (address a.b.entry 800) 800,[]⟩,
      ⟨address a.b.entry 802,fetchWidth (address a.b.entry 802) 802,[]⟩,
      ⟨address a.b.entry 804,fetchWidth (address a.b.entry 804) 804,[]⟩,
      ⟨address a.b.entry 808,fetchWidth (address a.b.entry 808) 808,[]⟩] : List Event) = _
    rw [conn];rfl
  have path := (((r0.path.append r1.path).append r2.path).append r3.path).append r4.path
  change Path engine .linuxRV a.b [_,_,_,_,_] s _ at path
  rw [log] at path
  have run := Route.block (c := c) path (retryFlagScope e)
  have stage : MarkedAt l a y 808 cur wire q key :=
    ⟨p4,((((h.sp.regKeep (dst := 5) (by decide)).regKeep (dst := 31) (by decide)).regKeep (dst := 31) (by decide)).regKeep (dst := 5) (by decide)),
      ((((h.conn.regKeep (dst := 5) (by decide)).regKeep (dst := 31) (by decide)).regKeep (dst := 31) (by decide)).regKeep (dst := 5) (by decide)),
      ((((h.cursor.regKeep (dst := 5) (by decide)).regKeep (dst := 31) (by decide)).regKeep (dst := 31) (by decide)).regKeep (dst := 5) (by decide)),
      ((((h.stop.regKeep (dst := 5) (by decide)).regKeep (dst := 31) (by decide)).regKeep (dst := 31) (by decide)).regKeep (dst := 5) (by decide)),
      ((((h.seen.regKeep (dst := 5) (by decide)).regKeep (dst := 31) (by decide)).regKeep (dst := 31) (by decide)).regKeep (dst := 5) (by decide)),h.mem⟩
  have next : Payload a y cur id n :=
    ⟨((((args.key.regKeep (dst := 5) (by decide)).regKeep (dst := 31) (by decide)).regKeep (dst := 31) (by decide)).regKeep (dst := 5) (by decide)),
      ((((args.len.regKeep (dst := 5) (by decide)).regKeep (dst := 31) (by decide)).regKeep (dst := 31) (by decide)).regKeep (dst := 5) (by decide)),
      ((((args.finish.regKeep (dst := 5) (by decide)).regKeep (dst := 31) (by decide)).regKeep (dst := 31) (by decide)).regKeep (dst := 5) (by decide))⟩
  by_cases reject : (context (view (bytes a a.initial) a.b.connection)).retried = false <;>
    simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,flags,retryClear,
      reject,if_true] at p5 run ⊢
  · exact ⟨_,run,stage.jump p5,⟨next.key.jump,next.len.jump,next.finish.jump⟩⟩
  · exact ⟨_,run,stage.skip p5,⟨next.key.skip,next.len.skip,next.finish.skip⟩⟩

end Quic.TPRead.RISCV64
