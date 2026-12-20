import Proofs.QuicOnClientHelloDeferred
import Proofs.QuicOnClientHelloRISCV64HeaderCost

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

structure ScanAt (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (off : Nat) (q : Offers) (mark : Address) : Prop where
  exit : ExitAt l a s off
  outside : Unpublished .linuxRV a.b (bytes a a.initial) (bytes a s)
  deferred : Deferred a.b (bytes a s) q mark
  conn : HasWord s 9 a.b.connection
  limit : HasWord s 20 a.b.stop
  work : HasWord s 26 a.b.work
  tls : HasWord s 18 a.b.tls
  base : HasWord s 25 a.b.stateBase
  key : HasWord s 22 (chosenKey a.b q)
  group : HasWord s 24 (chosenGroup q)
  flags : HasWord s 21 (indicators q)
  params : ∀ xs, q.params = some xs →
    wordAt (bytes a s) (cell .linuxRV a.b 152) = mark ∧
    wordAt (bytes a s) (cell .linuxRV a.b 160) = endOf mark xs

structure LoopAt (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (off : Nat) (cur : Address) (xs : Wire)
    (q : Offers) (mark : Address) : Prop where
  scan : ScanAt l a s off q mark
  input : Span a.b (bytes a s) cur xs
  cursor : HasWord s 19 cur

variable {q : Offers} {mark cur : Address} {xs : Wire}

theorem Reloaded.scan {origin : RAMMachine} {n prev : Nat} {k : Field}
    (h : Reloaded l a k origin s cur n) (e : Loaded l a)
    (start : ScanAt l a origin prev q mark) :
    ScanAt l a s (cursorOffset k + 6) q mark := by
  have same := h.reply.changed.kept
  refine ⟨h.exit start.exit,start.outside.trans same,start.deferred.preserved e.geometry same,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact h.kept (j := 9) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) start.conn
  · exact h.kept (j := 20) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) start.limit
  · exact h.kept (j := 26) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) start.work
  · exact h.kept (j := 18) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) start.tls
  · exact h.kept (j := 25) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) start.base
  · exact h.kept (j := 22) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) start.key
  · exact h.kept (j := 24) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) start.group
  · exact h.kept (j := 21) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) start.flags
  · intro data eq
    rw [h.reply.changed.word 152 (by decide) (by decide),
        h.reply.changed.word 160 (by decide) (by decide)]
    exact start.params _ eq

def setupLog (b : Buffers) : List Event :=
  [⟨address b.entry 456,fetchWidth (address b.entry 456) 456,[]⟩]

theorem setupScope (e : Loaded l a) : Scoped .linuxRV a.b (setupLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 456)
    (by change 456 + _ ≤ 1482;have := (fw 456).2;omega) (fw 456).1 noAccess) ?_
  exact .empty

theorem setup (e : Loaded l a) (c : Children RAMMachine) {values : List Nat}
    (h : PrefixAt l a s cur (cipherMask 0 values) xs 456) :
    ∃ t, Route engine .linuxRV a.b c ((setupLog a.b).map Observation.step) s t ∧
      LoopAt l a t 458 cur xs (initialOffers values) a.b.start := by
  obtain ⟨r,pc⟩ := one_add e h.exit.pc (lhs := 0) (rhs := 10) (dst := 19) (by decide +kernel)
    (inst456 s (e.controls _ h.exit.pc.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall]) 0 _ rfl h.next rfl
  rw [show (0 : Address) + cur = cur by simp] at r pc
  let t := regStep l.actualEntry 456 s 19 cur
  have path : Path engine .linuxRV a.b (setupLog a.b) s t := by
    unfold setupLog;rw [e.located.entry];exact r.path
  refine ⟨t,.block path (setupScope e),⟨⟨pc,h.exit.sp.regKeep (by decide),h.exit.bank⟩,
    fun v ok _ => h.outside v ok,?_,h.conn.regKeep (by decide),h.limit.regKeep (by decide),
    h.work.regKeep (by decide),h.tls.regKeep (by decide),h.base.regKeep (by decide),
    h.key.regKeep (by decide),h.group.regKeep (by decide),?_,?_⟩,h.tail,word_set (validReg _ (by decide)) _⟩
  · intro data eq;contradiction
  · rw [initialMask];exact h.flags.regKeep (by decide)
  · intro data eq;contradiction

end Quic.OnClientHello.RISCV64
