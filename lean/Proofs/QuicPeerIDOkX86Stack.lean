import Proofs.QuicPeerIDOkX86Choose
namespace Quic.PeerIDOk.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.PeerIDOk.Registered

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {win : Bool} {base : Val} {s t u : Cpu} {a : Val}


variable {i j n k : Nat} {v p : Val} {m l : Mem}

def loc (s : Cpu) (i : Nat) := offset (s.regs.rsp-344) i

theorem locNat (e : Entry win base s) (hi : i < 344) :
    (loc s i).toNat = s.regs.rsp.toNat-344+i := by
  have lo := e.stackLower
  have eq : (s.regs.rsp-344).toNat = s.regs.rsp.toNat-344 := slotNat e (n:=43) (by decide)
  rw [loc,offset,offset_nat _ _ (by omega),eq]

theorem locAdd (s : Cpu) (i j : Nat) :
    loc s i + BitVec.ofNat 64 j = loc s (i+j) := plus _ _ _

theorem locBusy (e : Entry win base s) (hi : i < 296) :
    ¬ scratchFree s (loc s i) := by
  have lo := e.stackLower
  unfold scratchFree outside
  rw [locNat e (by omega)]
  omega

theorem Stable.word (h : Stable s m) (e : Entry win base s) (hi : i+8 ≤ 296) (v : Val) :
    Stable s (m.writeSize .q (loc s i) v) := by
  intro p sep
  refine Eq.trans (writeN_outside m _ _ v 8 ?_) (h p sep)
  intro j hj eq
  rw [locAdd] at eq
  exact locBusy e (by omega) (eq ▸ sep)

theorem Stable.byte (h : Stable s m) (e : Entry win base s) (hi : i < 296) (v : Val) :
    Stable s (m.writeSize .b (loc s i) v) := by
  intro p sep
  refine Eq.trans (writeN_outside m _ _ v 1 ?_) (h p sep)
  intro j hj eq
  rw [locAdd] at eq
  exact locBusy e (by omega) (eq ▸ sep)

theorem Stable.call (h : Stable s m) (e : Entry win base s) (v : Val) :
    Stable s (m.writeSize .q (spillAddress s 44) v) := by
  intro p sep
  refine Eq.trans (writeN_outside m _ _ v 8 ?_) (h p sep)
  intro j hj eq
  subst p
  have := e.stackLower
  unfold scratchFree outside at sep
  rw [slotByte e (by decide) hj] at sep
  omega

theorem locSep (e : Entry win base s) (hi : i < 344) (hj : j < 344) (ne : i ≠ j) :
    loc s i ≠ loc s j := by
  intro eq
  have q := congrArg BitVec.toNat eq
  rw [locNat e hi,locNat e hj] at q
  omega

theorem otherWord (e : Entry win base s) (hi : i+8 ≤ 296) (hj : j+8 ≤ 296)
    (ne : i+8 ≤ j ∨ j+8 ≤ i) (m : Mem) (v : Val) :
    (m.writeSize .q (loc s j) v).readSize .q (loc s i) = m.readSize .q (loc s i) := by
  apply read_word_unchanged
  intro k hk
  apply writeN_outside
  intro r hr
  change r < 8 at hr
  rw [locAdd,locAdd]
  exact locSep e (by omega) (by omega) (by omega)

theorem selfByte (m : Mem) (a v : Val) :
    (m.writeSize .b a v).read a = v.setWidth 8 := by
  have eq := read_written_byte m a v 1 0 (by decide) (by decide)
  simpa using eq

theorem otherByte (e : Entry win base s) (hi : i < 296) (hj : j < 296)
    (ne : i ≠ j) (m : Mem) (v : Val) :
    (m.writeSize .b (loc s j) v).read (loc s i) = m.read (loc s i) := by
  apply writeN_outside
  intro k hk
  change k < 1 at hk
  rw [locAdd]
  exact locSep e (by omega) (by omega) (by omega)

theorem Stable.tlsByte (h : Stable s m) (e : Entry win base s) (hi : i < 704) :
    m.read (offset (tls s) i) = s.mem.read (offset (tls s) i) := by
  apply h.away e
  apply (e.separate _ _).1
  have last := e.tlsEnd
  unfold Native.inside
  rw [offset,offset_nat _ _ (by omega)]
  omega

end Quic.PeerIDOk.X86_64
