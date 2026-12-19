import Proofs.QuicTPReadRISCV64IntegerSites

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

structure IntegerArgs (a : Invocation) (s : RAMMachine) (key : Nat) (last : Address) : Prop where
  tag : HasWord s 22 (BitVec.ofNat 64 key)
  finish : HasWord s 24 last

theorem Payload.integerArgs (h : Payload a s cur id n) :
    IntegerArgs a s id.val (cur + BitVec.ofNat 64 n.val) := ⟨h.key,h.finish⟩

def integerMovesLog (b : Buffers) : List Event :=
  [⟨address b.entry 312,fetchWidth (address b.entry 312) 312,[]⟩,
   ⟨address b.entry 314,fetchWidth (address b.entry 314) 314,[]⟩]

theorem integerMovesScope (e : Loaded l a) : Scoped .linuxRV a.b (integerMovesLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 312)
    (by change 312 + _ ≤ 1088;have := (fw 312).2;omega) (fw 312).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 314)
    (by change 314 + _ ≤ 1088;have := (fw 314).2;omega) (fw 314).1 noAccess) ?_
  exact .empty

theorem integerStart (e : Loaded l a) (c : Children RAMMachine)
    (h : LoopAt l a s 312 cur wire q) (args : IntegerArgs a s key last) :
    ∃ t, Route engine .linuxRV a.b c ((integerMovesLog a.b).map Observation.step) s t ∧
      LoopAt l a t 316 cur wire q ∧ IntegerArgs a t key last ∧ HasWord t 10 cur ∧ HasWord t 11 last := by
  obtain ⟨r0,p1⟩ := one_add e h.pc (lhs := 0) (rhs := 19) (dst := 10) (by decide +kernel)
    (integerOpDecode0 s (e.controls _ h.pc.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h.cursor rfl
  rw [show (0 : Address) + cur = cur by simp] at r0 p1
  let u := regStep l.actualEntry 312 s 10 cur
  change At (a := a) l u 314 at p1
  have src : HasWord u 10 cur := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_add e p1 (lhs := 0) (rhs := 24) (dst := 11) (by decide +kernel)
    (integerOpDecode1 u (e.controls _ p1.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl (args.finish.regKeep (by decide)) rfl
  rw [show (0 : Address) + last = last by simp] at r1 p2
  let v := regStep l.actualEntry 314 u 11 last
  change At (a := a) l v 316 at p2
  have path : Path engine .linuxRV a.b (integerMovesLog a.b) s v := by
    have log : [observe (address l.actualEntry 312) 312 s,observe (address l.actualEntry 314) 314 u] = integerMovesLog a.b := by
      rw [← e.located.entry];rfl
    rw [← log]
    exact r0.path.append r1.path
  exact ⟨v,.block path (integerMovesScope e),⟨p2,
    (h.sp.regKeep (by decide)).regKeep (by decide),(h.conn.regKeep (by decide)).regKeep (by decide),
    (h.cursor.regKeep (by decide)).regKeep (by decide),(h.stop.regKeep (by decide)).regKeep (by decide),
    (h.seen.regKeep (by decide)).regKeep (by decide),h.mem⟩,
    ⟨(args.tag.regKeep (by decide)).regKeep (by decide),(args.finish.regKeep (by decide)).regKeep (by decide)⟩,
    src.regKeep (by decide),word_set (validReg _ (by decide)) _⟩

def integerInputLog (α : Type) (b : Buffers) (cur : Address) (v : Wire) :
    List (Observation (Sum (List Quic.Vget.TraceEvent) α)) :=
  (integerMovesLog b).map Observation.step ++ windowLog α .integer b cur v

theorem readInteger (e : Loaded l a) (z : DecoderGrant a) (rest : Children RAMMachine)
    (h : LoopAt l a s 312 cur wire q) (args : IntegerArgs a s key last)
    (seg : Segment a.b (bytes a a.initial) cur last v) (ne : v ≠ []) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a rest)
        (integerInputLog rest.Log a.b cur v) s t ∧
      LoopAt l a t 376 cur wire q ∧ HasWord t 10 (decodedStatus v) ∧
      IntegerArgs a t key last ∧ (∃ m, Reply .linuxRV a.b m (bytes a t) cur last v) ∧
      ∀ charge : rest.Log → Nat, cost (decoderCharge charge)
        (integerInputLog rest.Log a.b cur v) ≤ 130 := by
  obtain ⟨u,r,start,info,src,stop⟩ := integerStart e (decodedChildren a rest) h args
  have current : Segment a.b (bytes a u) cur last v := by
    refine ⟨seg.lower,seg.upper,seg.size,?_⟩
    intro i hi
    have hit := Quic.HeapAlloc.Registered.offset_in e.geometry.input seg.inside_input hi
    have pos : (cur + BitVec.ofNat 64 i).toNat = cur.toNat + i := by
      have := seg.size
      exact Quic.Copy.address_toNat _ _ (by omega)
    rw [← pos,start.mem.words.input e.geometry hit,pos,seg.byte i hi]
  obtain ⟨t,path,back,limit⟩ := decodeWindow .integer e z rest current ne
    start.pc start.sp src stop
  refine ⟨t,r.append path,start.back e back,back.status,⟨?_,?_⟩,⟨_,back.reply⟩,?_⟩
  · exact back.kept.word (by decide) info.tag
  · exact back.kept.word (by decide) info.finish
  · intro charge
    rw [integerInputLog,costAppend,costSteps]
    have len : (integerMovesLog a.b).length = 2 := rfl
    have := limit charge
    omega

end Quic.TPRead.RISCV64
