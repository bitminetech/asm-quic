import Proofs.QuicCertExtsRISCV64Leading

noncomputable section
namespace Quic.CertExts.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}



variable {d : Target} {i start : Nat} {critical : Bool}

open EthLib.Networking.Libp2p.Tls (libp2pOid)

def frontLog (b : Buffers) (d : Target) (xs : Key) :=
  if xs.head? = some 43 then firstHostLog b d ++ secondHostLog b d else firstHostLog b d

theorem frontBound (b : Buffers) (d : Target) (xs : Key) : (frontLog b d xs).length ≤ 7 := by
  have a : (firstHostLog b d).length = 4 := rfl
  have z : (secondHostLog b d).length = 3 := rfl
  unfold frontLog
  split
  · rw [List.length_append];omega
  · omega

variable {xs : Key}

theorem front (e : Loaded load a) (c : Posted a s 448 d i start critical)
    (data : Series a.b (original a) d.pos xs) (size : xs.length = 10) :
    ∃ t, Runs a (frontLog a.b d xs) s t ∧ Scoped .linuxRV a.b (frontLog a.b d xs) ∧
      bytes a t = bytes a s ∧ Posted a t
        (if xs.take 2 = [43,6] then 474 else 490) d i start critical := by
  obtain _|⟨x,xs⟩ := xs
  · simp at size
  obtain _|⟨y,ys⟩ := xs
  · simp at size
  obtain ⟨u,read,same,after,ptr⟩ := firstHost e c data.head
  have scope := firstHostScope e (d := d) data.head.fits
  unfold frontLog
  by_cases fst : x = 43
  · rw [if_neg (fun ne => ne fst)] at after
    obtain ⟨t,next,eq,result⟩ := secondHost e after data.tail.head ptr
    have last := secondHostScope e (d := d) data.tail.head.fits
    have pc : (if y ≠ 6 then 490 else 474) =
        (if (x::y::ys).take 2 = [43,6] then 474 else 490) := by
      by_cases snd : y = 6 <;> simp [fst,snd]
    rw [pc] at result
    rw [if_pos (show (x::y::ys).head? = some 43 by simp [fst])]
    exact ⟨t,read.append next,scope.append last,eq.trans same,result⟩
  · rw [if_pos fst] at after
    simp [fst]
    exact ⟨u,read,scope,same,after⟩

def hostLog (b : Buffers) (d : Target) (xs : Key) :=
  if d.width = 10 then
    let test := hostLengthLog b ++ hostSuffixLog b
    if d.suffix = 73185158820921601#64 then test ++ frontLog b d xs else test
  else hostLengthLog b

theorem hostBound (b : Buffers) (d : Target) (xs : Key) : (hostLog b d xs).length ≤ 16 := by
  have l : (hostLengthLog b).length = 2 := rfl
  have s : (hostSuffixLog b).length = 7 := rfl
  have f := frontBound b d xs
  unfold hostLog
  split
  · dsimp only
    split <;> simp only [List.length_append] <;> omega
  · omega

theorem host (e : Loaded load a) (c : Posted a s 418 d i start critical)
    (data : Series a.b (original a) d.pos xs) (len : xs.length = d.width)
    (lim : d.width ≤ 2048) (bits : packed xs = d.suffix) :
    ∃ t, Runs a (hostLog a.b d xs) s t ∧ Scoped .linuxRV a.b (hostLog a.b d xs) ∧
      bytes a t = bytes a s ∧ Posted a t
        (if xs = libp2pOid.data.toList then 474 else 490) d i start critical := by
  have iff : xs = libp2pOid.data.toList ↔
      d.width = 10 ∧ d.suffix = 73185158820921601#64 ∧ xs.take 2 = [43,6] := by
    rw [←matches_iff, matchesHost,len,bits]
    rfl
  simp only [iff]
  obtain ⟨u,read,eq,after⟩ := hostLength e c lim
  unfold hostLog
  by_cases size : d.width = 10
  · rw [if_neg (fun ne => ne size)] at after
    obtain ⟨v,test,same,res⟩ := hostSuffix e after
    have path := read.append test
    have sc := (hostLengthScope e).append (hostSuffixScope e)
    by_cases tail : d.suffix = 73185158820921601#64
    · rw [if_neg (fun ne => ne tail)] at res
      obtain ⟨t,run,scope,mem,out⟩ := front e res data (len.trans size)
      simp only [size,tail,true_and,if_true]
      exact ⟨t,path.append run,sc.append scope,mem.trans (same.trans eq),out⟩
    · rw [if_pos tail] at res
      simp only [size,tail,true_and,false_and,if_true,if_false]
      exact ⟨v,path,sc,same.trans eq,res⟩
  · rw [if_pos size] at after
    simp only [size,false_and,if_false]
    exact ⟨u,read,hostLengthScope e,eq,after⟩

end Quic.CertExts.RISCV64
