import Expected.QuicHistoryReserveX86_64
import Proofs.QuicHistoryReserveX86Load
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveX86At

namespace Quic.HistoryReserve.X86_64
open X86 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : Cpu}

variable {data next : Bytes} {dest cap i : Nat}

def loads (d : Data os.profile) (a : Nat) :=
  [cpu d.key 355 3 (some ((Offset d.b.state a),8)) none,
       cpu d.key 358 4 (some ((Offset (Offset d.b.state a) 8),8)) none,
       cpu d.key 362 4 (some ((Offset (Offset d.b.state a) 16),8)) none]

def stores (d : Data os.profile) (b : Nat) :=
  [cpu d.key 366 3 none (some ((Offset d.b.state b),8)),
       cpu d.key 369 4 none (some ((Offset (Offset d.b.state b) 8),8)),
       cpu d.key 373 4 none (some ((Offset (Offset d.b.state b) 16),8))]

def recordEvents (d : Data os.profile) (dest i : Nat) :=
  loads (os := os) d (d.key.g.source + 24*i) ++ stores (os := os) d (dest + 24*i)

attribute [local irreducible] word Write.apply

theorem copyLoads {a : Nat} (ha : Span c.d a 24) (h : At c data 355 s)
    (regs : Registers c s (.copying dest cap i)) (src : s.regs.rsi = Offset c.d.b.state a) :
    ∃ t, At c data 366 t ∧ Registers c t (.copying dest cap i) ∧
      t.regs.rax = word data a ∧ t.regs.rdx = word data (a+8) ∧ t.regs.r8 = word data (a+16) ∧
      Route c s (loads (os := os) c.d a) t := by
  obtain ⟨r₁,r₂,r₃,r₄,r₅,r₆,ptr,dst,n⟩ := regs
  have sa : s.regs.rsi = Offset c.d.b.state a := src
  obtain ⟨p1,h1⟩ := loadAt .rsi .rax 0 3 h 90 (by decide) rfl rfl
    (by change s.regs.rsi + 0 = _;rw [sa];simp) (ha.take (by decide)) rfl
  obtain ⟨p2,h2⟩ := loadAt .rsi .rdx 8 4 h1 91 (by decide) rfl rfl
    (by change s.regs.rsi + 8 = _;rw [sa];exact offPlus _ _ 8) (ha.part 8 (by decide) (by decide)) rfl
  obtain ⟨p3,h3⟩ := loadAt .rsi .r8 16 4 h2 92 (by decide) rfl rfl
    (by change s.regs.rsi + 16 = _;rw [sa];exact offPlus _ _ 16) (ha.part 16 (by decide) (by decide)) rfl
  refine ⟨_,h3,⟨r₁,r₂,r₃,r₄,r₅,r₆,ptr,dst,n⟩,rfl,rfl,rfl,?_⟩
  unfold loads
  simp only [offPlus]
  exact p1.cons (p2.cons p3)

theorem copyStores {a b : Nat} (hb : Span c.d b 24) (h : At c data 366 s)
    (regs : Registers c s (.copying dest cap i)) (sb : s.regs.rdi = Offset c.d.b.state b)
    (x : s.regs.rax = word data a) (y : s.regs.rdx = word data (a+8))
    (z : s.regs.r8 = word data (a+16)) :
    ∃ t, At c (copyStep data a b) 377 t ∧ Registers c t (.copying dest cap i) ∧
      Route c s (stores (os := os) c.d b) t := by
  obtain ⟨r₁,r₂,r₃,r₄,r₅,r₆,src,dst,n⟩ := regs
  obtain ⟨p4,h4⟩ := storeAt .rdi .rax 0 3 h 93 (by decide) rfl rfl
    (by change s.regs.rdi + 0 = _;rw [sb];simp) (hb.take (by decide)) (x := word data a) x
  obtain ⟨p5,h5⟩ := storeAt .rdi .rdx 8 4 h4 94 (by decide) rfl rfl
    (by change s.regs.rdi + 8 = _;rw [sb];exact offPlus _ _ 8) (hb.part 8 (by decide) (by decide)) (x := word data (a+8)) y
  obtain ⟨p6,h6⟩ := storeAt .rdi .r8 16 4 h5 95 (by decide) rfl rfl
    (by change s.regs.rdi + 16 = _;rw [sb];exact offPlus _ _ 16) (hb.part 16 (by decide) (by decide)) (x := word data (a+16)) z
  rw [wordNat,wordNat,wordNat] at h6
  have keep (j : Nat) (ok : j+8 ≤ 120) :
      localWord c (triple c s b (word data a) (word data (a+8)) (word data (a+16))) j =
        localWord c s j := by
    unfold triple
    rw [localPreserved (hb.part 16 (by decide) (by decide)) _ ok,
      localPreserved (hb.part 8 (by decide) (by decide)) _ ok,
      localPreserved (hb.take (by decide)) _ ok]
  refine ⟨_,h6,⟨r₁,r₂,r₃,(keep 8 (by decide)).trans r₄,(keep 24 (by decide)).trans r₅,
    (keep 0 (by decide)).trans r₆,src,dst,n⟩,?_⟩
  unfold stores
  simp only [offPlus]
  exact p4.cons (p5.cons p6)

theorem copyData (it : Iteration c.d dest i data next) (h : At c data 355 s)
    (regs : Registers c s (.copying dest cap i)) :
    ∃ t, At c next 377 t ∧ Registers c t (.copying dest cap i) ∧
      Route c s (recordEvents (os := os) c.d dest i) t := by
  rw [← it.step]
  obtain ⟨q,hq,rq,x,y,z,ps⟩ := copyLoads it.src h regs regs.2.2.2.2.2.2.1
  obtain ⟨t,ht,rt,pt⟩ := copyStores it.dst hq rq rq.2.2.2.2.2.2.2.1 x y z
  exact ⟨t,ht,rt,.append ps pt⟩


end Quic.HistoryReserve.X86_64
