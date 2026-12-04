import GeppettoExamples.AnchorCounter

def main : IO Unit := do
  IO.FS.createDirAll "idl"
  IO.FS.writeFile "idl/anchor_counter.json" GeppettoExamples.AnchorCounter.idlSpec.toJson
  IO.println "Generated idl/anchor_counter.json"
