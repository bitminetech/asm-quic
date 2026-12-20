import Proofs.QuicOnClientHelloRISCV64SuiteReject

noncomputable section
namespace Quic.OnClientHello.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnClientHello.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.TPRead (Wire)

open Quic.OnEE (word_read)

structure SuiteAt (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (cur last : Address) (xs ys : Wire) (mask : Address) (off : Nat) : Prop where
  exit : ExitAt l a s off
  outside : ∀ v : Address, ¬ (a.b.scratch .linuxRV).Contains v →
    bytes a s v.toNat = bytes a a.initial v.toNat
  window : Window a.b (bytes a s) cur last xs ys
  conn : HasWord s 9 a.b.connection
  limit : HasWord s 20 a.b.stop
  work : HasWord s 26 a.b.work
  tls : HasWord s 18 a.b.tls
  base : HasWord s 25 a.b.stateBase
  key : HasWord s 22 0
  group : HasWord s 24 0
  flags : HasWord s 21 mask
  cursor : HasWord s 10 cur
  bound : HasWord s 19 last
  savedEnd : HasWord s 23 last

def saveEndLog (b : Buffers) : List Event :=
  [⟨address b.entry 222,fetchWidth (address b.entry 222) 222,[]⟩]

theorem saveEndScope (e : Loaded l a) : Scoped .linuxRV a.b (saveEndLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 222)
    (by change 222 + _ ≤ 1482;have := (fw 222).2;omega) (fw 222).1 noAccess) ?_
  exact .empty

theorem saveSuiteEnd (e : Loaded l a) (c : Children RAMMachine)
    {body : Wire} {n : Nat} (h : SuiteLengthAt l a s body 222)
    (value : HasWord s 19 (a.b.start+2+32+1+2 + BitVec.ofNat 64 n))
    (fits : n ≤ body.length) :
    ∃ t, Route engine .linuxRV a.b c ((saveEndLog a.b).map Observation.step) s t ∧
      SuiteAt l a t (a.b.start+2+32+1+2) (a.b.start+2+32+1+2 + BitVec.ofNat 64 n)
        (body.take n) (body.drop n) 0 224 := by
  have g := e.geometry
  have f := h.exit
  obtain ⟨r0,p1⟩ := one_add e f.pc (lhs := 0) (rhs := 19) (dst := 23) (by decide +kernel)
    (inst222 s (e.controls _ f.pc.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl value rfl
  rw [show (0 : Address) + (a.b.start+2+32+1+2 + BitVec.ofNat 64 n) = a.b.start+2+32+1+2 + BitVec.ofNat 64 n by simp] at r0 p1
  let t := regStep l.actualEntry 222 s 23 (a.b.start+2+32+1+2 + BitVec.ofNat 64 n)
  change At (a := a) l t 224 at p1
  have events : [observe (address l.actualEntry 222) 222 s] =
      saveEndLog a.b := by rw [← e.located.entry];rfl
  have path := r0.path
  rw [events] at path
  exact ⟨t,.block path (saveEndScope e),⟨p1,f.sp.regKeep (by decide),f.bank⟩,
    h.outside,h.tail.takeWindow fits,
    h.conn.regKeep (by decide),h.limit.regKeep (by decide),h.work.regKeep (by decide),
    h.tls.regKeep (by decide),h.base.regKeep (by decide),h.key.regKeep (by decide),
    h.group.regKeep (by decide),h.flags.regKeep (by decide),h.next.regKeep (by decide),
    value.regKeep (by decide),word_set (validReg _ (by decide)) _⟩

end Quic.OnClientHello.RISCV64
