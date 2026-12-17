import Proofs.QuicShellReceiveX86Result
import Proofs.QuicShellReceiveRegions

namespace Quic.ShellUDP.Receive.X86_64.ReceiveProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86


variable {env : ShellReceive.Replies}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

open Quic.ShellReceive (Input Datagram)
variable {w : Input} {past : Prefix} {off : Nat} {fd : Word}

open Quic.ShellSockaddr (Within)

theorem lengthWrite (m : Mem) (a : Word) :
    MemoryFrame (Within a 4) m (m.writeSize .d a 32) :=
  fun q no => Quic.HeapAlloc.X86_64.writeN_other _ _ _ _ 4 (fun i hi eq => no ⟨i,hi,eq⟩)

theorem lengthValue (m : Mem) (a : Word) :
    (m.writeSize .d a 32).readSize .d a = 32 := by
  have diff (i j : Word) (h : i ≠ j) : (a+i == a+j) = false := by
    simp [h]
  have d (i : Word) (h : i ≠ 0) : (a+i == a) = false := by simp;exact h
  simp [Mem.readSize,Mem.writeSize,Size.bytes,Mem.readN,Mem.writeN,Mem.read,Mem.write,
    BitVec.add_assoc,diff,d]
  <;> rfl

theorem lenSafe (g : Geometry .receive (profile os) p) (x : Address)
    (hit : Within (lenPtr (profile os) p) 4 x) : transient os p x := by
  have room := lengthRoom g
  have hr := withinSelf (Nat.le_trans room.2 g.stackValid) hit
  have lo : (lenPtr (profile os) p).toNat ≤ x.toNat := hr.1
  have hi : x.toNat < (lenPtr (profile os) p).toNat+4 := hr.2
  rw [lenNat g] at lo hi
  refine ⟨withinRegion g.stackValid room hit,?_⟩
  cases os <;> simp only [profile,Quic.ShellAddress.X86_64.profile,frameSize,image,lenOffset,addrOffset] at hi ⊢ <;> omega

end Quic.ShellUDP.Receive.X86_64.ReceiveProof
