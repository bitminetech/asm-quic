import Models.AsmCrypto.EthLib.Cryptography.Hash.Sha256
import Models.AsmCrypto.Bounded
import EthLib.Cryptography.Hash.Sha256

namespace Quic.TlsHash.Bridge

open CryptoEth.Cryptography.Hash.Sha256

set_option maxHeartbeats 400000
set_option maxRecDepth 25000

theorem lengthField (n : Nat) :
    lengthBytes n = EthLib.Cryptography.Hash.Sha256.lengthBytes n := by
  unfold lengthBytes EthLib.Cryptography.Hash.Sha256.lengthBytes
  apply ByteArray.ext
  apply Array.ext
  · simp; rfl
  · intro i hi hj
    have hi' : i < 8 := by simpa using hi
    bounded_cases i <;> rfl

theorem padding (m : ByteArray) : pad m = EthLib.Cryptography.Hash.Sha256.pad m := by
  unfold pad EthLib.Cryptography.Hash.Sha256.pad CryptoEth.Cryptography.Hash.Padding.pad EthLib.Cryptography.Hash.Padding.pad
  rw [lengthField]
  rfl

def state (s : State) : EthLib.Cryptography.Hash.Sha256.State :=
  ⟨s.a,s.b,s.c,s.d,s.e,s.f,s.g,s.h⟩

def window (w : Window) : EthLib.Cryptography.Hash.Sha256.Window :=
  ⟨w.w0,w.w1,w.w2,w.w3,w.w4,w.w5,w.w6,w.w7,w.w8,w.w9,w.w10,w.w11,w.w12,w.w13,w.w14,w.w15⟩

theorem start (m : ByteArray) (i : Nat) (h : i + 64 ≤ m.size) :
    window (Window.ofBlock m i h) = EthLib.Cryptography.Hash.Sha256.Window.ofBlock m i h := rfl

theorem advance (w : Window) : window w.next = (window w).next := rfl

theorem one (s : State) (k w : UInt32) :
    state (round s k w) = EthLib.Cryptography.Hash.Sha256.round (state s) k w := rfl

theorem group (s : State) (w : Window) (i : Nat) (h : i + 16 ≤ 64) :
    state (rounds s w i h) = EthLib.Cryptography.Hash.Sha256.rounds (state s) (window w) i h := by
  simp only [rounds,EthLib.Cryptography.Hash.Sha256.rounds,one]
  rfl

def plus (s t : State) : State :=
  ⟨s.a+t.a,s.b+t.b,s.c+t.c,s.d+t.d,s.e+t.e,s.f+t.f,s.g+t.g,s.h+t.h⟩

def plus' (s t : EthLib.Cryptography.Hash.Sha256.State) : EthLib.Cryptography.Hash.Sha256.State :=
  ⟨s.a+t.a,s.b+t.b,s.c+t.c,s.d+t.d,s.e+t.e,s.f+t.f,s.g+t.g,s.h+t.h⟩

theorem plus_eq (s t : State) : state (plus s t) = plus' (state s) (state t) := rfl

theorem block (s : State) (m : ByteArray) (i : Nat) (h : i + 64 ≤ m.size) :
    state (compress s m i h) = EthLib.Cryptography.Hash.Sha256.compress (state s) m i h := by
  let w := Window.ofBlock m i h
  let run := rounds (rounds (rounds (rounds s w 0 (by decide)) w.next 16 (by decide))
    w.next.next 32 (by decide)) w.next.next.next 48 (by decide)
  change state (plus run s) = _
  rw [plus_eq]
  simp only [run,w,group,advance,start]
  rfl

theorem chain_eq (m : ByteArray) (n i : Nat) (h : i + 64*n ≤ m.size) (s : State) :
    state (chain compress m n i h s) = EthLib.Cryptography.Hash.Sha256.chain EthLib.Cryptography.Hash.Sha256.compress m n i h (state s) := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih => rw [chain,EthLib.Cryptography.Hash.Sha256.chain,ih,block]; rfl

theorem emit (s : State) : digest s = EthLib.Cryptography.Hash.Sha256.digest (state s) := by
  unfold digest EthLib.Cryptography.Hash.Sha256.digest
  have step (a : Array UInt8) (b : UInt8) : (ByteArray.mk a).push b = ⟨a.push b⟩ := rfl
  simp only [ByteArray.emptyWithCapacity, step, byteAt, EthLib.Cryptography.Hash.Sha256.byteAt, state]
  apply ByteArray.ext
  apply Array.ext'
  simp only [Array.toList_push, List.append_assoc, List.cons_append, List.nil_append]
  rfl

theorem hashed (m : ByteArray) : CryptoEth.Cryptography.Hash.Sha256.hash m = EthLib.Cryptography.Hash.Sha256.hash m := by
  unfold CryptoEth.Cryptography.Hash.Sha256.hash EthLib.Cryptography.Hash.Sha256.hash
  simp only [emit,chain_eq,padding]
  rfl

theorem digest_eq (m : ByteArray) : hash32 m = EthLib.Cryptography.Hash.Sha256.hash32 m := by
  apply Vector.ext
  intro i hi
  simp only [hash32,EthLib.Cryptography.Hash.Sha256.hash32,Vector.getElem_mk,hashed]

#print axioms digest_eq
end Quic.TlsHash.Bridge
