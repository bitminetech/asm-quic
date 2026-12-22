import Proofs.QuicPeerIDOkX86Resume
namespace Quic.PeerIDOk.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.PeerIDOk.Registered

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {win : Bool} {base : Val} {s t u : Cpu} {a : Val}


variable {i j k n : Nat} {m l : Mem} {q : Bool} {v p x : Val}

def idCount (s : Cpu) := idSize (size s)

def computed (s : Cpu) := result s.mem.read (tls s) (size s) (extent s)

theorem idBound (s : Cpu) : idCount s ≤ 44 := by
  unfold idCount idSize
  split <;> omega

theorem agrees.store (h : agrees s m) (e : Entry win base s) (lo : 256 ≤ j) (hi : j+8 ≤ 296) (v : Val) :
    agrees s (m.writeSize .q (loc s j) v) := by
  refine Eq.trans ?_ h
  apply collect_same
  intro k hk
  have bound : idSize (size s) ≤ 44 := idBound s
  rw [show offset (idPtr s) k = loc s (190+k) from locAdd s 190 k]
  apply writeN_outside _ _ _ _ 8
  intro y hy
  rw [locAdd]
  exact locSep e (by omega) (by omega) (by omega)

theorem agrees.resultEq (h : agrees s m) (e : Entry win base s) (f : Stable s m) :
    (Quic.BytesIs.reference m.read (idPtr s) (expected s) (idCount s) (extent s)).2 = computed s := by
  refine checked_result _ _ _ _ _ _ h ?_
  apply collect_same
  intro i hi
  have := e.idBound
  rw [show offset (tls s+656) i = offset (tls s) (656 + i) from plus _ 656 i]
  exact f.tlsByte e (by omega)

def argMem (s : Cpu) (m : Mem) :=
  (m.writeSize .q (loc s 256) (BitVec.ofNat 64 (idCount s))).writeSize .q (loc s 264) (BitVec.ofNat 64 (extent s))

structure Counts (s : Cpu) (m : Mem) : Prop where
  stable : Stable s m
  first : m.readSize .q (loc s 256) = BitVec.ofNat 64 (idCount s)
  second : m.readSize .q (loc s 264) = BitVec.ofNat 64 (extent s)
  key : agrees s m

theorem counts (e : Entry win base s) (h : Prepared base s t) : Counts s (argMem s t.mem) := by
  unfold argMem
  refine ⟨(h.stable.word e (by decide) _).word e (by decide) _,?_,read_write_word _ _ _,
    (h.bytes.store e (by decide) (by decide) _).store e (by decide) (by decide) _⟩
  rw [otherWord e (by decide) (by decide) (by decide),read_write_word]

theorem Counts.call (e : Entry win base s) (h : Counts s m) (v : Val) :
    Counts s (m.writeSize .q (spillAddress s 44) v) := by
  refine ⟨h.stable.call e v,(returnWord e (by decide) _ _).trans h.first,
    (returnWord e (by decide) _ _).trans h.second,?_⟩
  refine Eq.trans ?_ h.key
  apply collect_same
  intro i hi
  have bound : idSize (size s) ≤ 44 := idBound s
  rw [show offset (idPtr s) i = loc s (190 + i) from locAdd s 190 i]
  exact returnOther e (by omega) _ _

structure Args (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = comparePC base
  live : t.ms = none
  df : t.flags.df = false
  sp : t.regs.rsp = spillAddress s 44
  left : t.regs.rdi = idPtr s
  count : t.regs.rsi = loc s 256
  right : t.regs.rdx = expected s
  extent : t.regs.rcx = loc s 264
  out : t.regs.r8 = loc s 272
  ret : t.mem.readSize .q t.regs.rsp = base+362
  values : Counts s t.mem

end Quic.PeerIDOk.X86_64
