import Proofs.QuicShellBindTable
import Proofs.QuicShellBindRISCV64DecodeEntry
import Proofs.QuicShellBindFlow

noncomputable section
namespace Quic.ShellUDP.Bind.RISCV64.BindProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM hiding Address
open Quic.RISCV64.WordRAM
open Quic.ShellInit.RISCV64 (r Holds alignedOffset wordRegs read2 write2 add_immediate
  read5 read6 read9 read10 read11 read18 write5 write6 write9 write10 write11 write18
  executeLoad run_store_word)

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

variable {env : ShellBind.Replies}
variable {c : Layout} {p : Key} {l : Load .linuxRV} {s t u : RAMMachine} {n k : Nat}


open Quic.ShellBind (Input Replies)
variable {w : Input} {i off : Nat} {fd : Word}

open Quic.ShellSockaddr (Within)
open Quic.ShellSockaddr.RISCV64 (read)

theorem tableChange (e : Loaded c l p s) {a n : Nat}
    (same : ∀ j, j < 176 → j < a ∨ a+n ≤ j →
      u.mem[(plus (c.physical p.arg) j).toNat]? = t.mem[(plus (c.physical p.arg) j).toNat]?) :
    Change p ((model c).reader t) ((model c).reader u) a n := by
  constructor
  · intro j hj sep
    change read u (c.physical (plus p.arg j)) = read t (c.physical (plus p.arg j))
    rw [e.contextMap _ hj]
    unfold Quic.ShellSockaddr.RISCV64.read
    rw [same j hj sep]
  · intro j hj sep
    apply congrArg some
    apply wordCongr
    intro i hi
    rw [e.contextMap _ (by omega)]
    unfold plus
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact same _ (by omega) (by omega)

theorem tableWord (e : Loaded c l p s) (t : RAMMachine) (a : Nat) (fit : a < 176) :
    ((model c).reader t).word (plus p.arg a) = some (word t (plus (c.physical p.arg) a)) := by
  change some (word t (c.physical (plus p.arg a))) = _
  rw [e.contextMap a fit]

theorem namedFrame (e : Loaded c l p s) (h : Named c p w env t)
    (same : ∀ x, c.frame.Contains x → u.mem[x.toNat]? = t.mem[x.toNat]?) :
    Named c p w env u := by
  have keep (j : Nat) (hj : j < 36) :
      read u (c.physical (plus (addr .linuxRV p) j)) =
      read t (c.physical (plus (addr .linuxRV p) j)) := by
    have hit : c.frame.Contains (c.physical (plus (addr .linuxRV p) j)) := by
      change c.frame.Contains (c.physical (plus (p.frame .bind .linuxRV) 112 + BitVec.ofNat 64 j))
      rw [Bind.plus_add,e.native.stackMap _ (by omega)]
      exact offset_in e.stackValid (show inside c.frame c.stack 160 from
        ⟨Nat.le_refl _,Nat.le_refl _⟩) (show 112 + j < 160 by omega)
    unfold Quic.ShellSockaddr.RISCV64.read
    rw [same _ hit]
  have k0 : read u (c.physical (addr .linuxRV p)) = read t (c.physical (addr .linuxRV p)) := by
    simpa [plus] using keep 0 (by decide)
  have later (j : Nat) (hj : j < 4) :
      read u (c.physical (plus (lenPtr .linuxRV p) j)) =
      read t (c.physical (plus (lenPtr .linuxRV p) j)) := by
    have ptr : plus (lenPtr .linuxRV p) j = plus (addr .linuxRV p) (32+j) := by
      simp only [lenPtr,lenOffset,addr,plus,BitVec.ofNat_add,BitVec.add_assoc]
    rw [ptr];exact keep _ (by omega)
  have l0 : read u (c.physical (lenPtr .linuxRV p)) = read t (c.physical (lenPtr .linuxRV p)) := by
    simpa [plus] using later 0 (by decide)
  refine ⟨Eq.trans ?_ h.length,Eq.trans ?_ h.header,?_⟩
  · simp only [mappedBytes,Layout.snapshot,BitVec.add_assoc,BitVec.reduceAdd,l0]
    erw [later 3 (by decide),later 2 (by decide),later 1 (by decide)]
    rfl
  · simp only [mappedBytes,Layout.snapshot,k0]
    erw [keep 1 (by decide)]
    rfl
  · intro i lo hi
    have := shortSource w.address.family
    exact (keep i (by omega)).trans (h.source i lo hi)

theorem tableCount (e : Loaded c l p s)
    (input : Inputs .linux ((model c).reader s) p w)
    (same : ContextSame p ((model c).reader s) ((model c).reader t)) :
    ((model c).reader t).word (p.arg+8) = some (BitVec.ofNat 64 w.sockets.length) := by
  have each (i : Nat) (hi : i < 8) :
      read t (plus (c.physical (p.arg+8)) i) = read s (plus (c.physical (p.arg+8)) i) := by
    have hit := offset_in e.geometry.buffer (inside_offset e.geometry.buffer (d := 8)
      (w := 8) (show 8+8 ≤ 176 by decide) (by decide)) hi
    have val := same _ hit
    have eq : c.physical (plus p.arg 8 + BitVec.ofNat 64 i) = plus (c.physical (p.arg+8)) i := by
      change _ = plus (c.physical (plus p.arg 8)) i
      rw [Bind.plus_add,e.contextMap _ (by omega),e.contextMap _ (by decide)]
      exact (Bind.plus_add _ _ _).symm
    rw [← eq];exact val
  refine Eq.trans ?_ input.count
  apply congrArg some
  change word t (c.physical (p.arg+8)) = word s (c.physical (p.arg+8))
  have zero := each 0 (by decide)
  simp only [plus,BitVec.add_zero] at zero
  unfold word
  erw [each 7 (by decide),each 6 (by decide),each 5 (by decide),each 4 (by decide),
    each 3 (by decide),each 2 (by decide),each 1 (by decide),zero]
  rfl

end Quic.ShellUDP.Bind.RISCV64.BindProof
