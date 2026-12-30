module type_parameter_resource.lib

export fn sealed b -> r : b~Bool, r~Type
    if b then Int else Bool
